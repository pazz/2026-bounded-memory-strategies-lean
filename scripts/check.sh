#!/usr/bin/env bash
# Gatekeeper for the Lean formalisation. Run from anywhere:
#
#   scripts/check.sh               full check (build, sorry scan, axioms, freeze)
#   scripts/check.sh --no-build    skip `lake build`, the dependency fingerprints and the
#                                  axiom audit (checks imports against existing build artefacts)
#   scripts/check.sh --freeze NAME...
#                                  record the three digests (below) of the statements NAME
#                                  (e.g. lemma_5_10_stmt) in FMS/Statements/FROZEN.
#                                  Only after an independent review of their fidelity to
#                                  the paper.
#   scripts/check.sh --freeze-toolchain
#                                  record the digest of lean-toolchain, lakefile.toml and
#                                  lake-manifest.json as the FROZEN entry `@toolchain`. After
#                                  a toolchain or Mathlib bump; an independent review then
#                                  confirms that all statements still mean the same.
#   scripts/check.sh --freeze-hypotheses
#                                  record the code digest of FMS/Hypotheses.lean (comments
#                                  removed, scripts/code-digest.pl) as the FROZEN entry
#                                  `@hypotheses`. Only after an independent review of the
#                                  change.
#   scripts/check.sh --refreeze-docs [NAME...]
#                                  for each frozen statement (all, or the NAMEs) whose source
#                                  digest changed while its code digest and dependency
#                                  fingerprint did not, record the new source digest. Refuses,
#                                  and exits 1, for every statement with any other change: that
#                                  needs an independent review and --freeze. Needs no review.
#   scripts/check.sh --rename MAPFILE
#                                  rename frozen statements and the constants they use without
#                                  changing their meaning. MAPFILE has lines `OLD NEW` (short or
#                                  full names; scripts/rename-map.py). For every frozen statement
#                                  OLD (renamed to NEW, or unrenamed): its current code digest,
#                                  with every identifier token NEW replaced by OLD, must equal
#                                  the recorded code digest of OLD, and its current dependency
#                                  fingerprint, computed with every project-owned constant name
#                                  renamed back (StmtDeps.lean), must equal the recorded
#                                  fingerprint of OLD. Then FROZEN is rewritten under the new
#                                  names with the current digests (source, code, fingerprint).
#                                  Refuses, writing nothing, on any mismatch or clash. Needs
#                                  no further review when it passes.
#
# FROZEN records three SHA-256 digests per statement NAME:
#   NAME        source: its block (docstring, `def` line, indented body), whitespace collapsed;
#   NAME@code   code: the same block with all comments removed (scripts/stmt-hashes.pl), so
#               documentation edits leave it unchanged and code edits change it;
#   NAME@deps   dependency fingerprint: an exact serialisation of the elaborated statement and
#               of every project-owned constant it uses, transitively, proofs excluded
#               (scripts/StmtDeps.lean, scripts/stmt-deps.pl). Editing a definition in Defs/
#               or a helper in Statements/ changes it for every statement using it.
# one entry `<sha256>  @toolchain`: lean-toolchain, lakefile.toml, lake-manifest.json; and one
# entry `<sha256>  @hypotheses`: FMS/Hypotheses.lean without comments, so that docstring edits
# leave it unchanged and any code edit (a new field, a weaker premise) changes it.
#
# Fails (exit 1) unless all of the following hold:
#   0. everything under FMS/ is a directory or a regular `.lean` file (no symlinks), apart
#      from FMS/Statements/FROZEN and the `path` entries of scripts/gate-allow.txt;
#   1. every module under FMS/ is imported by FMS.lean;
#   2. `lake build` passes;
#   3. no `sorry`, `admit`, `sorryAx` or `admitGoal` token (outside comments and strings,
#      scripts/scan.pl with the shared lexer scripts/FMSLex.pm) in FMS/Statements/,
#      FMS/Defs/, FMS/Hypotheses.lean or FMS.lean, and elsewhere only in files listed in
#      the sorry-allowed block of the optional file $SORRY_LIST (below); if that file is
#      absent, no file may contain them;
#   4. no `axiom` token anywhere in FMS/ or FMS.lean, and no build-time code (`initialize`,
#      `elab`, `macro`, `syntax`, `#eval`, `run_cmd`, `unsafe`, `IO`, `Lean`, ...: the list
#      is in scripts/scan.pl) except the `token` entries of scripts/gate-allow.txt, each
#      with its exact number of occurrences and a justification;
#   5. every statement recorded in FROZEN exists and has the recorded source and code
#      digests and (with a build) dependency fingerprint. A change of the source digest
#      alone is reported as docs-only drift (fix: --refreeze-docs); any other change as
#      code or semantic drift (fix: an independent review and --freeze). All of them fail.
#      Every constant named `..._stmt` in an FMS module must be a definition
#      `FMS.Statements.<name>` in a file under FMS/Statements/. The toolchain and Mathlib
#      pins must match the `@toolchain` entry, and FMS/Hypotheses.lean the `@hypotheses`
#      entry;
#   6. every theorem proving a `..._stmt` (possibly taking hypothesis structures from
#      FMS.Hypotheses as explicit arguments, reported as `assumes=[...]`) depends only on
#      propext, Classical.choice, Quot.sound, and on sorryAx only if its module is in the
#      sorry-allowed block (checked in Lean, independently of step 3), and
#      proves a statement `FMS.Statements.<name>` that is frozen; every frozen statement
#      is concluded by some such theorem without statement premises (an AUDIT record); no
#      `def`, `abbrev`, `instance` or `opaque` has a `..._stmt` as its type; and no module
#      under FMS declares an axiom.
set -uo pipefail

cd "$(dirname "$0")/.." || exit 2
# Set only by --rename, for its own runs of stmt-hashes.pl and StmtDeps.lean.
unset FMS_RENAME_INVERSE
FROZEN=FMS/Statements/FROZEN
# Optional list of files that may contain `sorry`, between the markers
# `<!-- sorry-allowed:begin -->` and `<!-- sorry-allowed:end -->`. Absent: none may.
SORRY_LIST=PROGRESS.md
fail=0
err()  { echo "FAIL: $*"; fail=1; }
warn() { echo "warn: $*"; }
die()  { echo "check.sh: $*" >&2; exit 1; }

lean_files() { find FMS -name '*.lean' | sort; }
ALLOW=scripts/gate-allow.txt
HYPS=FMS/Hypotheses.lean

# Entries of scripts/gate-allow.txt of kind $1 (`token` or `path`), without the kind.
allow_entries() {
  [[ -f $ALLOW ]] || return 0
  awk -v kind="$1" '$1 == kind { $1 = ""; sub(/^ /, ""); print }' "$ALLOW"
}

# Print one line per entry under FMS/ that is a symlink, or neither a directory nor a
# regular `.lean` file, apart from FROZEN and the `path` entries of scripts/gate-allow.txt.
# Symlinks are never allowed (Lake and `find` would see different trees).
tree_problems() {
  local p paths
  paths=$(allow_entries path | awk '{print $1}')
  [[ -d FMS && ! -L FMS ]] || echo "FMS is not a directory"
  [[ -f FMS.lean && ! -L FMS.lean ]] || echo "FMS.lean is not a regular file"
  while IFS= read -r -d '' p; do
    if [[ -L $p ]]; then echo "$p is a symlink"
    elif [[ -d $p || ( -f $p && $p == *.lean ) ]]; then :
    elif [[ -f $p ]] && { [[ $p == "$FROZEN" ]] || grep -qxF "$p" <<<"$paths"; }; then :
    else echo "$p is not a regular .lean file (and not allowed in $ALLOW)"
    fi
  done < <(find FMS -mindepth 1 -print0)
}

# Code digest of FMS/Hypotheses.lean (comments removed).
hyps_digest() { perl scripts/code-digest.pl "$HYPS"; }
stmt_files() { find FMS/Statements -name '*.lean' 2>/dev/null | sort; }

# "<source>  <name>  <file>:<line>  <code>" for every statement in FMS/Statements/.
stmt_hashes() { stmt_files | xargs -d '\n' -r perl scripts/stmt-hashes.pl; }

# "<name>  <fingerprint>" for every statement. Needs a built project. Fails (non-zero, no
# output) if Lean or the digest script fails or the producer's output is incomplete.
stmt_deps() {
  local raw rc
  mkdir -p .lake || die "cannot create .lake"
  raw=$(mktemp .lake/stmt-deps.XXXXXX) || return 1
  lake env lean scripts/StmtDeps.lean > "$raw" 2>&1; rc=$?
  if [[ $rc -ne 0 ]]; then
    grep -E 'error' "$raw" | head -5 >&2
    rm -f "$raw"; return 1
  fi
  perl scripts/stmt-deps.pl < "$raw"; rc=$?
  rm -f "$raw"
  return $rc
}

# Digest of every Lean source file under FMS/ and of FMS.lean (the build's snapshot).
tree_digest() { { lean_files && printf '%s\n' FMS.lean "${TOOLCHAIN_FILES[@]}"; } | xargs -d '\n' sha256sum | sha256sum; }

# Digest of the toolchain and Mathlib pins (file names included).
TOOLCHAIN_FILES=(lean-toolchain lakefile.toml lake-manifest.json)
toolchain_digest() {
  local out
  out=$(sha256sum "${TOOLCHAIN_FILES[@]}") || return 1
  sha256sum <<<"$out" | cut -d' ' -f1
}

# Current digests: SRC, CODE, LOC, CNT (definitions of the name), DEPS (by full name).
declare -A SRC CODE LOC CNT DEPS
load_current() {  # $1: output of stmt_hashes
  local s n l c
  while read -r s n l c; do
    [[ -z "${n:-}" ]] && continue
    SRC[$n]=$s; CODE[$n]=$c; LOC[$n]=$l; CNT[$n]=$(( ${CNT[$n]:-0} + 1 ))
  done <<<"$1"
}
load_deps() {  # $1: output of stmt_deps
  local n d
  while read -r n d; do [[ -n "${n:-}" ]] && DEPS[$n]=$d; done <<<"$1"
}

# Recorded digests: RSRC, RCODE, RDEPS; FNAMES lists the frozen names in file order.
# RTOOL is the `@toolchain` entry, RHYP the `@hypotheses` entry.
declare -A RSRC RCODE RDEPS
FNAMES=()
RTOOL=""
RHYP=""
load_frozen() {
  local h n
  while read -r h n; do
    [[ -z "${h:-}" || $h == \#* ]] && continue
    case $n in
      @toolchain) RTOOL=$h ;;
      @hypotheses) RHYP=$h ;;
      *@code) RCODE[${n%@code}]=$h ;;
      *@deps) RDEPS[${n%@deps}]=$h ;;
      *)      [[ -n "${RSRC[$n]:-}" ]] || FNAMES+=("$n"); RSRC[$n]=$h ;;
    esac
  done < "$FROZEN"
}

# Verdict for a frozen statement: ok, docs (only the source digest changed), or a reason
# why an independent review and --freeze are needed. $2 = 1 if DEPS is loaded.
verdict() {
  local n=$1 withdeps=$2
  if [[ -z "${CNT[$n]:-}" ]]; then echo "missing: no longer defined in FMS/Statements/"
  elif [[ ${CNT[$n]} -ne 1 ]]; then echo "duplicate: defined ${CNT[$n]} times"
  elif [[ -z "${RCODE[$n]:-}" || -z "${RDEPS[$n]:-}" ]]; then
    echo "incomplete record: FROZEN lacks $n@code or $n@deps; re-run --freeze"
  elif [[ ${CODE[$n]} != "${RCODE[$n]}" ]]; then echo "code drift: its code (not only comments) changed"
  elif [[ ${CODE[$n]} == ERR && ${SRC[$n]} != "${RSRC[$n]}" ]]; then
    echo "code drift: no code digest (interpolated string, or unclosed comment or literal), so a docs-only change cannot be certified"
  elif [[ $withdeps -eq 1 && -z "${DEPS[FMS.Statements.$n]:-}" ]]; then echo "semantic drift: no current fingerprint"
  elif [[ $withdeps -eq 1 && ${DEPS[FMS.Statements.$n]} != "${RDEPS[$n]}" ]]; then
    echo "semantic drift: the elaborated statement or a definition it uses changed"
  elif [[ ${SRC[$n]} != "${RSRC[$n]}" ]]; then echo docs
  else echo ok
  fi
}

# Write FROZEN from RSRC/RCODE/RDEPS for the names in FNAMES: to a temporary file in the
# same directory, validated (every entry well formed, exactly three per statement, $1
# statements), then renamed over FROZEN.
write_frozen() {
  local expect=$1 tmp n
  tmp=$(mktemp "$FROZEN.XXXXXX") || die "cannot create a temporary file next to $FROZEN"
  {
    echo "# Frozen statements. Written only by scripts/check.sh (--freeze: after an independent"
    echo "# review of fidelity to the paper; --refreeze-docs: documentation-only changes). See"
    echo "# the header of check.sh. Per statement: <sha256>  NAME (source),"
    echo "# <sha256>  NAME@code (code without comments), <sha256>  NAME@deps (dependency"
    echo "# fingerprint of the elaborated statement). <sha256>  @toolchain: the toolchain and"
    echo "# Mathlib pins (--freeze-toolchain). <sha256>  @hypotheses: FMS/Hypotheses.lean"
    echo "# without comments (--freeze-hypotheses, after an independent review)."
    echo "$RTOOL  @toolchain"
    [[ -z "$RHYP" ]] || echo "$RHYP  @hypotheses"
    for n in "${FNAMES[@]}"; do
      echo "${RSRC[$n]}  $n"
      echo "${RCODE[$n]}  $n@code"
      echo "${RDEPS[$n]}  $n@deps"
    done
  } > "$tmp" || { rm -f "$tmp"; die "cannot write $tmp"; }
  if ! awk -v expect="$expect" '
      /^#/ || NF == 0 { next }
      NF != 2 || (!($2 ~ /@code$/ && $1 == "ERR") && (length($1) != 64 || $1 !~ /^[0-9a-f]+$/)) {
        print "bad line " NR ": " $0; bad = 1; next }
      $2 == "@toolchain" { ntool++; next }
      $2 == "@hypotheses" { nhyp++; next }
      $2 ~ /^@/ { print "unknown entry " $2; bad = 1; next }
      { name = $2; kind = "src"
        if (name ~ /@code$/) { kind = "code"; sub(/@code$/, "", name) }
        else if (name ~ /@deps$/) { kind = "deps"; sub(/@deps$/, "", name) }
        if (seen[name, kind]++) { print "duplicate entry " $2; bad = 1 }
        names[name] = 1 }
      END {
        n = 0
        for (s in names) {
          n++
          if (!seen[s, "src"] || !seen[s, "code"] || !seen[s, "deps"]) { print "incomplete " s; bad = 1 }
        }
        if (n != expect) { print "expected " expect " statements, found " n; bad = 1 }
        if (ntool != 1) { print "expected one @toolchain entry, found " ntool + 0; bad = 1 }
        if (nhyp > 1) { print "expected at most one @hypotheses entry, found " nhyp; bad = 1 }
        exit bad
      }' "$tmp"; then
    rm -f "$tmp"; die "refusing to install an invalid FROZEN (left unchanged)"
  fi
  chmod --reference="$FROZEN" "$tmp" 2>/dev/null || chmod 644 "$tmp"
  local after
  after=$(tree_digest) || die "cannot verify final source and pin snapshot"
  [[ $after == "$before" ]] || { rm -f "$tmp"; die "sources or pins changed; nothing written"; }
  mv -f "$tmp" "$FROZEN" || { rm -f "$tmp"; die "cannot replace $FROZEN"; }
}

# Modes that write FROZEN: take a lock, snapshot the sources, build, fingerprint, and check
# that the sources did not change meanwhile (so all digests describe one snapshot).
prepare_write() {
  command -v flock >/dev/null || die "flock (util-linux) is required to write FROZEN"
  mkdir -p .lake || die "cannot create .lake"
  exec 9>.lake/FROZEN.lock || die "cannot open .lake/FROZEN.lock"
  flock -w 900 9 || die "another check.sh is writing FROZEN; timed out waiting for it"
  local hashes deps pins
  before=$(tree_digest) || die "cannot read the sources"
  local problems
  problems=$(tree_problems)
  [[ -z $problems ]] || die "$problems"
  load_frozen || die "cannot read FROZEN"
  pins=$(toolchain_digest) || die "cannot read pins"
  [[ "$pins" == "$RTOOL" ]] || die "toolchain/Mathlib changed; re-review before freezing"
  package_roots
  hashes=$(stmt_hashes) || die "scripts/stmt-hashes.pl failed"
  lake build >/dev/null || die "lake build failed; cannot fingerprint statements"
  deps=$(stmt_deps) || die "computing the dependency fingerprints failed"
  check_imports built
  load_current "$hashes"
  load_deps "$deps"
}

package_roots() {
  FMS_PINNED_LIBS=$(python3 scripts/package-roots.py) || die "invalid Lake project configuration"
  export FMS_PINNED_LIBS
}

check_imports() {
  local probe result
  probe=$(mktemp .lake/ImportGraphXXXXXX.lean) || die "cannot create import probe"
  {
    echo 'import Lean' &&
    if [[ $1 == built ]]; then echo 'import FMS'; else cat FMS.lean; fi &&
    echo && cat scripts/ImportGraph.lean
  } > "$probe" || die "cannot write import probe"
  [[ -s $probe ]] || die "empty generated import probe"
  result=$(lake env lean "$probe" 2>&1) || { rm -f "$probe"; die "$result"; }
  rm -f "$probe"
  [[ ${result##*$'\n'} == "IMPORTS OK" ]] || die "import probe did not finish"
}

# ---------------------------------------------------------------- freeze mode
if [[ "${1:-}" == "--freeze" ]]; then
  shift
  [[ $# -gt 0 ]] || { echo "usage: $0 --freeze NAME..."; exit 2; }
  prepare_write
  for name in "$@"; do
    [[ -n "${CNT[$name]:-}" ]] || die "no statement named $name in FMS/Statements/"
    [[ ${CNT[$name]} -eq 1 ]] || die "$name is defined more than once"
    [[ -n "${DEPS[FMS.Statements.$name]:-}" ]] \
      || die "no dependency fingerprint for FMS.Statements.$name (does it elaborate?)"
  done
  for name in "$@"; do
    [[ -n "${RSRC[$name]:-}" ]] || FNAMES+=("$name")
    RSRC[$name]=${SRC[$name]}; RCODE[$name]=${CODE[$name]}
    RDEPS[$name]=${DEPS[FMS.Statements.$name]}
    [[ ${CODE[$name]} != ERR ]] || warn "$name has no code digest (interpolated string?); --refreeze-docs will refuse it"
  done
  [[ -n "$RTOOL" ]] || die "FROZEN has no @toolchain entry; run --freeze-toolchain first"
  write_frozen "${#FNAMES[@]}"
  for name in "$@"; do echo "frozen: $name"; done
  exit 0
fi

# ------------------------------------------------------ freeze-toolchain mode
if [[ "${1:-}" == "--freeze-toolchain" ]]; then
  command -v flock >/dev/null || die "flock (util-linux) is required to write FROZEN"
  mkdir -p .lake || die "cannot create .lake"
  exec 9>.lake/FROZEN.lock || die "cannot open .lake/FROZEN.lock"
  flock -w 900 9 || die "another check.sh is writing FROZEN; timed out waiting for it"
  before=$(tree_digest) || die "cannot snapshot sources and pins"
  package_roots
  load_frozen || die "cannot read FROZEN"
  RTOOL=$(toolchain_digest) || die "cannot read ${TOOLCHAIN_FILES[*]}"
  [[ -n "$RTOOL" ]] || die "empty toolchain digest"
  write_frozen "${#FNAMES[@]}"
  echo "frozen: @toolchain ($RTOOL)"
  exit 0
fi

# ----------------------------------------------------- freeze-hypotheses mode
if [[ "${1:-}" == "--freeze-hypotheses" ]]; then
  command -v flock >/dev/null || die "flock (util-linux) is required to write FROZEN"
  mkdir -p .lake || die "cannot create .lake"
  exec 9>.lake/FROZEN.lock || die "cannot open .lake/FROZEN.lock"
  flock -w 900 9 || die "another check.sh is writing FROZEN; timed out waiting for it"
  before=$(tree_digest) || die "cannot snapshot sources and pins"
  problems=$(tree_problems)
  [[ -z $problems ]] || die "$problems"
  load_frozen || die "cannot read FROZEN"
  RHYP=$(hyps_digest) || die "cannot compute the code digest of $HYPS (unlexable?)"
  [[ $RHYP =~ ^[0-9a-f]{64}$ ]] || die "bad code digest of $HYPS"
  write_frozen "${#FNAMES[@]}"
  echo "frozen: @hypotheses ($RHYP)"
  exit 0
fi

# --------------------------------------------------------- refreeze-docs mode
# Authorised only by the two SHA-256 digests: unchanged code (comments removed) and an
# unchanged exact serialisation of the elaborated statement and its project-owned dependencies.
if [[ "${1:-}" == "--refreeze-docs" ]]; then
  shift
  prepare_write
  if [[ $# -gt 0 ]]; then names=("$@"); else names=("${FNAMES[@]}"); fi
  nre=0; nref=0; refrozen=()
  for name in "${names[@]}"; do
    if [[ -z "${RSRC[$name]:-}" ]]; then
      echo "REFUSED: $name is not frozen; it needs an independent review and --freeze"; nref=$((nref + 1))
      continue
    fi
    v=$(verdict "$name" 1)
    case $v in
      ok) ;;
      docs) RSRC[$name]=${SRC[$name]}; refrozen+=("$name"); nre=$((nre + 1)) ;;
      *) echo "REFUSED: $name ($v); needs an independent review and --freeze"; nref=$((nref + 1)) ;;
    esac
  done
  [[ $nre -eq 0 ]] || write_frozen "${#FNAMES[@]}"
  for name in "${refrozen[@]}"; do echo "refrozen (docs only): $name (${LOC[$name]})"; done
  echo "refrozen: $nre, refused: $nref"
  [[ $nref -eq 0 ]] || exit 1
  exit 0
fi

# ---------------------------------------------------------------- rename mode
# Authorised by the same two digests as --refreeze-docs, compared modulo the renaming: the
# code (comments removed) with new identifiers replaced by old ones, and the exact
# serialisation of the elaborated statement and its project-owned dependencies with new
# constant names replaced by old ones. The inverse renaming must be injective on what is
# compared: a code text that still contains an old name (CLASH), or a project-owned
# constant that still has an old name component (RENAMECLASH), is refused.
if [[ "${1:-}" == "--rename" ]]; then
  [[ $# -eq 2 ]] || { echo "usage: $0 --rename MAPFILE"; exit 2; }
  [[ -f $2 ]] || die "no renaming map $2"
  mkdir -p .lake || die "cannot create .lake"
  map=$(mktemp "$PWD/.lake/rename-map.XXXXXX") || die "cannot create a temporary file"
  trap 'rm -f "$map"' EXIT
  python3 scripts/rename-map.py "$2" > "$map" || die "invalid renaming map $2"
  declare -A FWD=()
  while read -r o nw; do [[ -n "${o:-}" ]] && FWD[$o]=$nw; done < "$map"
  prepare_write
  export FMS_RENAME_INVERSE=$map
  ihashes=$(stmt_hashes) || die "scripts/stmt-hashes.pl failed under the renaming"
  ideps=$(stmt_deps) || die "computing the dependency fingerprints under the renaming failed (RENAMECLASH?)"
  unset FMS_RENAME_INVERSE
  declare -A ICODE=() IDEPS=()
  while read -r _ n _ c; do [[ -n "${n:-}" ]] && ICODE[$n]=$c; done <<<"$ihashes"
  while read -r n d; do [[ -n "${n:-}" ]] && IDEPS[$n]=$d; done <<<"$ideps"
  declare -A NSRC=() NCODE=() NDEPS=() TAKEN=()
  newnames=(); nref=0; nren=0
  for o in "${FNAMES[@]}"; do
    nw=${FWD[$o]:-$o}
    why=""
    if [[ -n "${TAKEN[$nw]:-}" ]]; then why="$nw is also the new name of ${TAKEN[$nw]}"
    elif [[ $nw != "$o" && -n "${CNT[$o]:-}" ]]; then why="$o is still defined in FMS/Statements/"
    elif [[ $nw != "$o" && -n "${RSRC[$nw]:-}" ]]; then why="$nw is already frozen"
    elif [[ -z "${CNT[$nw]:-}" ]]; then why="$nw is not defined in FMS/Statements/"
    elif [[ ${CNT[$nw]} -ne 1 ]]; then why="$nw is defined ${CNT[$nw]} times"
    elif [[ -z "${RCODE[$o]:-}" || -z "${RDEPS[$o]:-}" ]]; then why="incomplete record for $o"
    elif [[ ${RCODE[$o]} == ERR ]]; then why="no recorded code digest for $o"
    elif [[ ${ICODE[$nw]:-} == CLASH ]]; then why="code drift: the code of $nw still contains an old name"
    elif [[ ${ICODE[$nw]:-} != "${RCODE[$o]}" ]]; then
      why="code drift: its code differs from that of $o by more than the renaming"
    elif [[ -z "${DEPS[FMS.Statements.$nw]:-}" ]]; then why="semantic drift: no current fingerprint for $nw"
    elif [[ ${IDEPS[FMS.Statements.$o]:-} != "${RDEPS[$o]}" ]]; then
      why="semantic drift: the elaborated statement or a definition it uses changed beyond the renaming"
    fi
    if [[ -n $why ]]; then
      echo "REFUSED: $o -> $nw ($why)"; nref=$((nref + 1)); continue
    fi
    TAKEN[$nw]=$o
    newnames+=("$nw")
    NSRC[$nw]=${SRC[$nw]}; NCODE[$nw]=${CODE[$nw]}; NDEPS[$nw]=${DEPS[FMS.Statements.$nw]}
    [[ $nw == "$o" ]] || nren=$((nren + 1))
  done
  if [[ $nref -ne 0 ]]; then
    echo "renamed: 0 (FROZEN unchanged), refused: $nref"; exit 1
  fi
  FNAMES=("${newnames[@]}")
  for nw in "${FNAMES[@]}"; do
    RSRC[$nw]=${NSRC[$nw]}; RCODE[$nw]=${NCODE[$nw]}; RDEPS[$nw]=${NDEPS[$nw]}
  done
  write_frozen "${#FNAMES[@]}"
  for o in "${!FWD[@]}"; do
    [[ -n "${TAKEN[${FWD[$o]}]:-}" ]] && echo "renamed: $o -> ${FWD[$o]}"
  done | sort
  echo "renamed: $nren, re-recorded: ${#FNAMES[@]} statements, refused: 0"
  exit 0
fi

build=1
[[ "${1:-}" == "--no-build" ]] && build=0
build_ok=$build

# ------------------------------------------------- 0. regular source tree
echo "== source tree"
while IFS= read -r problem; do
  [[ -n $problem ]] && err "$problem"
done <<<"$(tree_problems)"

# ------------------------------------------------- 1. imports are complete
package_roots
# ---------------------------------------------------------------- 2. build
if [[ $build -eq 1 ]]; then
  echo "== lake build"
  lake build || { err "lake build failed"; build_ok=0; }
fi

echo "== imports"
if [[ $build_ok == 1 ]]; then check_imports built; elif [[ $build == 0 ]]; then check_imports source; fi

# ---------------------------------------------------- 3./4. sorry and axiom
echo "== sorry, axiom and build-time code scan"
# One path per line; a leading "- " and backticks are optional. A missing $SORRY_LIST
# (as in the public release) is an empty list; an unreadable one is an error.
if [[ -e $SORRY_LIST || -L $SORRY_LIST ]]; then
  allowed=$(sed -n '/<!-- sorry-allowed:begin -->/,/<!-- sorry-allowed:end -->/p' "$SORRY_LIST" \
            | sed -nE 's/^\s*(-\s*)?`?([^` ]+\.lean)`?.*/\2/p') || die "cannot read sorry allowances"
else
  allowed=
fi
scan=$({ lean_files && echo FMS.lean; } | xargs -d '\n' -r perl scripts/scan.pl) \
  || die "scripts/scan.pl failed"
nsorry=0
declare -A NBUILD=() BUILDLOC=()
while read -r kind loc tok rest; do
  [[ -z "$kind" ]] && continue
  file=${loc%%:*}
  case $kind in
    lexerror) err "cannot lex $file $rest; the scan cannot see its tokens" ;;
    axiom) err "axiom at $loc (external results go in Hypotheses.lean as structures)" ;;
    build)
      NBUILD["$file $tok"]=$(( ${NBUILD["$file $tok"]:-0} + 1 ))
      BUILDLOC["$file $tok"]+=" $loc" ;;
    sorry)
      if [[ $file == FMS/Statements/* || $file == FMS/Defs/* || $file == FMS/Hypotheses.lean || $file == FMS.lean ]]; then
        err "$tok at $loc (never allowed in Statements/, Defs/, Hypotheses.lean, FMS.lean)"
      elif [[ $tok == sorry || $tok == admit ]] && grep -qxF "$file" <<<"$allowed"; then
        nsorry=$((nsorry + 1))
      elif [[ $tok == sorry || $tok == admit ]]; then
        err "$tok at $loc (file not in the sorry-allowed list)"
      else
        err "$tok at $loc (only \`sorry\` or \`admit\`, and only in files in the sorry-allowed list)"
      fi ;;
    *) err "scripts/scan.pl: unexpected record $kind $loc" ;;
  esac
done <<<"$scan"
# Build-time code: each (file, token) must match a `token` entry of gate-allow.txt exactly.
declare -A ALLOWED_BUILD=()
while read -r afile atok acount _; do
  [[ -z "${afile:-}" ]] && continue
  ALLOWED_BUILD["$afile $atok"]=$acount
  [[ ${NBUILD["$afile $atok"]:-0} == "$acount" ]] \
    || err "$ALLOW allows $acount \`$atok\` in $afile, found ${NBUILD["$afile $atok"]:-0} (update the entry, with review)"
done < <(allow_entries token)
for key in "${!NBUILD[@]}"; do
  [[ -n "${ALLOWED_BUILD[$key]:-}" ]] \
    || err "build-time code \`${key#* }\` at${BUILDLOC[$key]} (not allowed in FMS/; see $ALLOW)"
done
echo "sorries in in-progress files: $nsorry"
echo "allowed build-time tokens: ${#ALLOWED_BUILD[@]} entries in $ALLOW"

# ------------------------------------------------------- 5. frozen statements
echo "== frozen statements"
hashes=$(stmt_hashes) || err "scripts/stmt-hashes.pl failed"
load_current "$hashes"
load_frozen || die "cannot read FROZEN"
for n in "${!CNT[@]}"; do
  [[ ${CNT[$n]} -eq 1 ]] || err "statement name $n defined ${CNT[$n]} times"
  [[ -n "${RSRC[$n]:-}" ]] || warn "statement $n (${LOC[$n]}) is not frozen yet"
done
withdeps=0
if [[ $build_ok -eq 1 ]]; then
  if deps=$(stmt_deps); then
    load_deps "$deps"; withdeps=1
  else
    err "computing the dependency fingerprints failed"
  fi
fi
ndocs=0
for n in "${FNAMES[@]}"; do
  v=$(verdict "$n" $withdeps)
  case $v in
    ok) ;;
    docs)
      err "docs-only drift: $n (${LOC[$n]}); code unchanged$([[ $withdeps -eq 1 ]] && echo ' and fingerprint unchanged'), run scripts/check.sh --refreeze-docs"
      ndocs=$((ndocs + 1)) ;;
    *) err "$n${LOC[$n]:+ (${LOC[$n]})}: $v; needs an independent review and --freeze" ;;
  esac
done
cur_tool=$(toolchain_digest) || err "cannot read ${TOOLCHAIN_FILES[*]}"
if [[ -z "$RTOOL" ]]; then
  err "FROZEN has no @toolchain entry; run scripts/check.sh --freeze-toolchain"
elif [[ "$cur_tool" != "$RTOOL" ]]; then
  err "toolchain/Mathlib changed (${TOOLCHAIN_FILES[*]}); re-run the full review and --freeze-toolchain"
fi
if [[ -z "$RHYP" ]]; then
  err "FROZEN has no @hypotheses entry; after an independent review of $HYPS, run scripts/check.sh --freeze-hypotheses"
elif ! cur_hyp=$(hyps_digest); then
  err "cannot compute the code digest of $HYPS (unlexable?)"
elif [[ "$cur_hyp" != "$RHYP" ]]; then
  err "hypotheses drift: the code of $HYPS (not only comments) changed; needs an independent review, then --freeze-hypotheses"
fi
echo "frozen: ${#FNAMES[@]}"
[[ $withdeps -eq 1 ]] && echo "dependency fingerprints checked"
[[ $ndocs -eq 0 ]] || echo "docs-only drift in $ndocs statements (fix: scripts/check.sh --refreeze-docs)"

# ---------------------------------------------------------- 6. axiom audit
if [[ $build_ok -eq 1 ]]; then
  echo "== axiom audit"
  mkdir -p .lake || die "cannot create .lake"
  cat > .lake/AxiomAudit.lean <<'LEAN' || die "cannot write axiom audit"
import FMS
import Lean
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- The `..._stmt` in `FMS.Statements` that a type concludes, after its binders. -/
def stmtConclusion? (ty : Expr) : Option Name :=
  match ty.getForallBody.getAppFn with
  | .const c _ =>
    match c with
    | .str p s => if p == `FMS.Statements && s.endsWith "_stmt" then some c else none
    | _ => none
  | _ => none

/-- Audit every theorem whose type is a statement `..._stmt`. The first strings name the
frozen statements, those after `|` the modules allowed to contain `sorry`. -/
elab "#fms_axiom_audit" names:str* "|" sorryOk:str* : command => do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut frozen : NameSet := {}
  let mut frozenList : Array Name := #[]
  for short in names do
    frozen := frozen.insert (.str `FMS.Statements short.getString)
    frozenList := frozenList.push (.str `FMS.Statements short.getString)
  let mut sorryMods : NameSet := {}
  for m in sorryOk do
    sorryMods := sorryMods.insert m.getString.toName
  let mut covered : NameSet := {}
  let mut n : Nat := 0
  for (name, info) in (← getEnv).constants.toList do
    -- A definition (`def`, `abbrev`, `instance`, `opaque`) of a statement type is not a
    -- proof the audit checks; none is allowed. No FMS module may declare an axiom.
    match info with
    | .defnInfo _ | .opaqueInfo _ =>
      if let some st := stmtConclusion? info.type then
        logError m!"{name} is a definition, not a theorem, whose type is the statement {st}"
      continue
    | .axiomInfo _ =>
      if let some mod ← findModuleOf? name then
        if (`FMS).isPrefixOf mod then logError m!"{name} is an axiom declared in {mod}"
      continue
    | _ => pure ()
    let .thmInfo val := info | continue
    -- Premises. Peel the whole binder prefix. If the conclusion is a
    -- `..._stmt`, each premise must be explicit and non-dependent and either
    --   * a structure declared in the module `FMS.Hypotheses` (provenance checked), or
    --   * a paper statement: a `..._stmt` definition in the `FMS.Statements` namespace.
    -- Anything else is an error. A theorem with statement premises is an intermediate lemma
    -- ("X from Y"): its axioms are audited, but it does not count as a proof of X.
    let env ← getEnv
    let mut ty := val.type
    let mut hyps : Array Name := #[]
    let mut uses : Array Name := #[]
    let mut badPrem : Array String := #[]
    while ty.isForall do
      let .forallE bn d b bi := ty | break
      let mut ok := false
      if bi == .default && !b.hasLooseBVars then
        if let .const h _ := d then
          let mod ← findModuleOf? h
          if mod == some `FMS.Hypotheses && isStructure env h then
            hyps := hyps.push h; ok := true
          else if h.getPrefix == `FMS.Statements then
            if let .str _ hs := h then
              if hs.endsWith "_stmt" && (env.find? h matches some (.defnInfo _)) then
                uses := uses.push h; ok := true
      unless ok do badPrem := badPrem.push s!"{bn} : {d}"
      ty := b
    let .const stmt _ := ty | continue
    let .str _ s := stmt | continue
    unless s.endsWith "_stmt" do continue
    -- Only `FMS.Statements.<name>` counts (a `Weak.<name>_stmt` decoy is an error, and
    -- StmtDeps.lean rejects such constants anyway).
    unless stmt.getPrefix == `FMS.Statements do
      logError m!"{name} concludes {stmt}, which is not a statement FMS.Statements.{s}"
      continue
    for needed in uses.push stmt do
      unless frozen.contains needed do logError m!"{name} uses or proves {needed}, which is not frozen"
    unless badPrem.isEmpty do
      logError m!"{name} concludes {s} under premises that are neither FMS.Hypotheses structures nor paper statements: {badPrem}"
    let axs ← collectAxioms name
    let bad := axs.filter fun a => !allowed.contains a && a != ``sorryAx
    unless bad.isEmpty do
      logError m!"{name} depends on non-standard axioms {bad}"
    -- sorry: only in a module of the sorry-allowed list. Checked
    -- here on the elaborated proof, independently of the text scan.
    if axs.contains ``sorryAx then
      let mod ← findModuleOf? name
      unless mod.any sorryMods.contains do
        logError m!"{name} depends on sorryAx and its module {mod} is not in the sorry-allowed list"
    n := n + 1
    if uses.isEmpty then
      covered := covered.insert stmt
      -- A plain string, so the message formatter cannot wrap the line (scripts parse it).
      IO.println (toString s!"AUDIT {name} {stmt} sorry={axs.contains ``sorryAx} axioms={axs.toList} assumes={hyps.toList}")
    else
      IO.println (toString s!"INTERMEDIATE {name} {stmt} sorry={axs.contains ``sorryAx} axioms={axs.toList} assumes={hyps.toList} uses={uses.toList}")
  -- Coverage: every frozen statement is concluded by a theorem without statement premises.
  for f in frozenList do
    unless covered.contains f do
      logError m!"frozen statement {f} has no AUDIT record: no theorem concludes it without statement premises"
  IO.println s!"AUDITED {n}"

LEAN
  # Modules allowed to contain sorry: the paths of the sorry-allowed block, as module names.
  sorry_mods=$(sed -nE 's#^(.*)\.lean$#\1#p' <<<"$allowed" | tr '/' '.')
  FMS_SORRY_MODULES=$sorry_mods python3 -c 'import json, os, sys
mods = [m for m in os.environ["FMS_SORRY_MODULES"].split("\n") if m]
q = lambda xs: [json.dumps(x, ensure_ascii=False) for x in xs]
print("#fms_axiom_audit", *q(sys.argv[1:]), "|", *q(mods))' \
    "${FNAMES[@]}" >> .lake/AxiomAudit.lean || die "cannot supply frozen names to audit"
  [[ -s .lake/AxiomAudit.lean ]] || die "incomplete axiom audit (empty generated file)"
  out=$(lake env lean .lake/AxiomAudit.lean 2>&1); rc=$?
  printf '%s\n' "$out"
  [[ $rc -eq 0 ]] || err "axiom audit failed"
  awk -v frozen="${#FNAMES[@]}" '
    done { bad = 1 }
    /^(AUDIT|INTERMEDIATE) / { count++; next }
    /^AUDITED [0-9]+$/ { done = 1; if ($2 != count + 0) bad = 1; next }
    { bad = 1 }
    END { exit (bad || !done || (frozen && !count)) }
  ' <<<"$out" || err "incomplete axiom audit (records or trailer missing or inconsistent)"
fi

echo
if [[ $fail -eq 0 ]]; then echo "check.sh: OK"; else echo "check.sh: FAILED"; fi
exit $fail
