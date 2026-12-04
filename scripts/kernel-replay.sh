#!/usr/bin/env bash
# Independent kernel replay of the FMS environment.
#
#   scripts/kernel-replay.sh             from the project root, after `lake build` (CI runs this)
#   scripts/kernel-replay.sh --modules   faster local variant, see below
#
# Runs `leanchecker`, the kernel re-checker shipped with the Lean toolchain since v4.28
# (formerly the separate lean4checker repository, which is deprecated and has no tags
# past v4.29; source: src/lean/LeanChecker.lean in the toolchain). It is therefore pinned
# by lean-toolchain and is not a dependency of FMS. It reads .olean files with
# environment extensions unloaded and initializers disabled (`withImportModules`, i.e.
# `importModules (loadExts := false)`), so no project code runs.
#
# Default: `leanchecker --fresh FMS`. Every constant in the import closure of the root
# module FMS (all FMS modules, and the parts of Mathlib, Batteries and Lean core that they
# import) is replayed through the kernel into an empty environment. Nothing is taken from
# the .olean files without kernel re-checking. Measured on 2026-12-03 (Lean v4.36.0,
# Mathlib v4.36.0, 202 FMS modules): 12.5 min single-threaded, 3.9 GB resident, on a
# loaded 4-core laptop; affordable on a GitHub runner (16 GB, 6 h job limit).
#
# --modules: `leanchecker M` for every module M under FMS., in parallel
# (KERNEL_REPLAY_JOBS, default 2), each in its own process against its imports. This
# re-checks every FMS declaration but trusts the imported Mathlib/core .olean files.
# Measured: 10 min with 2 jobs. Plain `leanchecker FMS` (all modules in one process)
# reached 9 GB and crashed with SIGSEGV after 12 minutes on the same machine, hence one
# process per module. `leanchecker M` checks every module with prefix M, so the root
# `FMS` is not passed in this mode; it only imports, and tools/fms-audit fails if it
# declares a constant. The module list is the source tree; check.sh verifies that it
# equals FMS's import graph.
#
# `lake env` only sets LEAN_PATH and PATH (the lakefile is TOML: no project code runs).
set -u
cd "$(dirname "$0")/.." || exit 2

if [[ $# -eq 0 ]]; then
  echo "== kernel replay: leanchecker --fresh FMS"
  start=$SECONDS
  if lake env leanchecker --fresh FMS; then
    echo "kernel-replay: OK (--fresh FMS, $((SECONDS - start))s)"; exit 0
  else
    echo "kernel-replay: FAILED (--fresh FMS)"; exit 1
  fi
elif [[ $# -ne 1 || $1 != --modules ]]; then
  echo "usage: scripts/kernel-replay.sh [--modules]" >&2; exit 2
fi

jobs=${KERNEL_REPLAY_JOBS:-2}
mods=$(find FMS -name '*.lean' | sort | sed -e 's/\.lean$//' -e 's#/#.#g')
[[ -n $mods ]] || { echo "kernel-replay: no modules found"; exit 1; }
n=$(wc -l <<<"$mods")
logdir=$(mktemp -d) || exit 2
trap 'rm -rf "$logdir"' EXIT
echo "== kernel replay of $n FMS modules (leanchecker, $jobs parallel)"
export logdir
printf '%s\n' "$mods" | lake env xargs -P "$jobs" -I{} bash -c '
  m=$1; start=$SECONDS
  if leanchecker "$m" >"$logdir/$m.log" 2>&1; then
    echo "ok   $m ($((SECONDS - start))s)"
  else
    rc=$?; echo "FAIL $m (exit $rc)"; sed "s/^/  /" "$logdir/$m.log"; touch "$logdir/$m.failed"
  fi' _ {}
nfail=$(find "$logdir" -name '*.failed' | wc -l)
if [[ $nfail -eq 0 ]]; then
  echo "kernel-replay: OK ($n modules)"
else
  echo "kernel-replay: FAILED ($nfail of $n modules)"; exit 1
fi
