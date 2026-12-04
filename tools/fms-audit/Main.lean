/-
Standalone axiom and statement audit of the built FMS environment.

Usage, from the project root after `lake build`:

    lake env tools/fms-audit/.lake/build/bin/fms-audit FMS/Statements/FROZEN

`lake env` only sets `LEAN_PATH` (the FMS lakefile is TOML, so no project code runs).

What this program trusts and what it does not.

* It is compiled from this file alone against the Lean toolchain; it neither imports nor
  links any FMS code, and it never evaluates a constant of the loaded environment.
* It loads the `.olean` files of `FMS` and its imports with
  `Lean.importModules (loadExts := false)` and never calls `enableInitializersExecution`.
  In Lean v4.36.0 (`src/lean/Lean/Environment.lean`, `finalizeImport`), `initialize`
  and `[init]` declarations run only through `runInitAttrs`, which
  `finalizePersistentExtensions` calls only when `loadExts` is true; and `runInitAttrs`
  itself throws unless `isInitializerExecutionEnabled`
  (`src/lean/Lean/Compiler/InitAttr.lean`, `runInitAttrs`;
  `src/lean/Lean/ImportingFlag.lean`). `Lean.initializing` is only a flag that
  `withImporting` raises during the import; it lets initializers that do run update
  global references, and does not itself run anything. No native code of FMS is loaded
  (no plugins). The program asserts at run time that initializer execution is disabled
  before and after the import.
* Since environment extensions are not loaded, nothing recorded by project code in an
  extension (for instance a cache of axioms per declaration, which Lean's own
  `collectAxioms` consults) is read. Only the kernel constant table is used, and the
  axiom closure is computed here, from the constants' types and values.
* It does not re-check proofs in the kernel; that is `leanchecker`'s job (see
  `README.md`, "Independent checks"). Together: every FMS declaration is accepted by
  the kernel, and the frozen statements are proved by theorems whose axioms are standard.

Checks (each failure is printed as `FAIL ...`; the exit code is 1 if any occurs):
1. initializer execution is disabled before and after the import;
2. no constant declared in a module `FMS` or `FMS.*` is an axiom;
3. every name in FROZEN is a definition `FMS.Statements.<name>` declared in a module
   under `FMS.Statements`;
4. every theorem of an FMS module whose conclusion, after its binders, is a constant
   `FMS.Statements.*_stmt` concludes a frozen statement, and each of its premises is
   explicit, non-dependent, and either a structure or class declared in `FMS.Hypotheses`
   or a frozen statement; its axiom closure is a subset of
   {propext, Classical.choice, Quot.sound}, each declared in Lean's `Init`;
5. every frozen statement has at least one such theorem whose premises are all
   `FMS.Hypotheses` structures (a proof, as opposed to an intermediate lemma "X from Y");
6. no definition or opaque constant of an FMS module has a `_stmt` as its conclusion;
7. the root module `FMS` declares no constant (`scripts/kernel-replay.sh --modules`
   replays every module under `FMS.` but not the root, see there).
-/
import Lean.Environment
import Lean.Util.Path
import Lean.Util.FoldConsts

open Lean

namespace FMSAudit

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The module that declares `n`, if `n` is imported. -/
def moduleOf? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

def isFMSModule (m : Name) : Bool := (`FMS).isPrefixOf m

/-- The `FMS.Statements.*_stmt` constant that a type concludes after all its binders. -/
def stmtConclusion? (ty : Expr) : Option Name :=
  match ty.getForallBody.getAppFn with
  | .const c _ =>
    match c with
    | .str p s => if p == `FMS.Statements && s.endsWith "_stmt" then some c else none
    | _ => none
  | _ => none

/-- The constants that `c` directly depends on (as in `Lean.CollectAxioms.collect`). -/
def directDeps (c : ConstantInfo) : Array Name :=
  match c with
  | .axiomInfo v  => v.type.getUsedConstants
  | .defnInfo v   => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v    => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .quotInfo v   => v.type.getUsedConstants
  | .ctorInfo v   => v.type.getUsedConstants.push v.induct
  | .recInfo v    => v.type.getUsedConstants ++ v.all.toArray ++
                       v.rules.foldl (fun acc r => acc ++ r.rhs.getUsedConstants) #[]
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray ++ v.all.toArray

structure State where
  deps    : Std.HashMap Name (Array Name) := {}
  failures : Array String := #[]

abbrev M := StateT State IO

def fail (msg : String) : M Unit := do
  IO.println s!"FAIL {msg}"
  modify fun s => { s with failures := s.failures.push msg }

/-- The axioms in the transitive dependency closure of `root`. Fails closed: a referenced
constant missing from the environment is reported. -/
def axiomsOf (env : Environment) (root : Name) : M (Array Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[root]
  let mut axs : Array Name := #[]
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.constants.find? c | do
      fail s!"{root}: depends on {c}, which is not in the environment"; continue
    if info matches .axiomInfo _ then axs := axs.push c
    let ds ← match (← get).deps[c]? with
      | some ds => pure ds
      | none => do
        let ds := directDeps info
        modify fun s => { s with deps := s.deps.insert c ds }
        pure ds
    for d in ds do
      unless seen.contains d do todo := todo.push d
  return axs.qsort Name.lt

/-- The names of the frozen statements: the second field of every line of FROZEN that is
not a comment and whose name contains no `@`. -/
def readFrozen (path : System.FilePath) : IO (Array Name) := do
  let mut out := #[]
  for line in (← IO.FS.lines path) do
    if line.startsWith "#" || line.trimAscii.isEmpty then continue
    match (line.splitOn " ").filter (· ≠ "") with
    | [_, n] => unless n.contains '@' do out := out.push (.str `FMS.Statements n)
    | _ => throw <| IO.userError s!"malformed FROZEN line: {line}"
  return out

def run (frozenPath : System.FilePath) : M Unit := do
  if (← isInitializerExecutionEnabled) then
    fail "initializer execution is enabled before the import"
  let frozen ← readFrozen frozenPath
  if frozen.isEmpty then fail "FROZEN lists no statements"
  let frozenSet : NameSet := frozen.foldl (·.insert ·) {}
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `FMS }] {} (loadExts := false)
  if (← isInitializerExecutionEnabled) then
    fail "initializer execution is enabled after the import"
  let nFMS := (env.header.moduleNames.filter isFMSModule).size
  IO.println s!"loaded {env.header.moduleNames.size} modules ({nFMS} under FMS), {env.constants.map₁.size} constants"
  -- (3) frozen statements are definitions in FMS.Statements modules.
  for f in frozen do
    match env.constants.find? f, moduleOf? env f with
    | some (.defnInfo _), some m =>
      unless (`FMS.Statements).isPrefixOf m do
        fail s!"frozen statement {f} is declared in {m}, not under FMS.Statements"
    | _, _ => fail s!"frozen statement {f} is not a definition in the environment"
  -- (2), (4), (6): one pass over the constants of FMS modules.
  let mut covered : NameSet := {}
  let mut nThm := 0
  let consts := env.constants.map₁.toList.toArray.qsort (fun a b => Name.lt a.1 b.1)
  for (name, info) in consts do
    let some mod := moduleOf? env name | continue
    unless isFMSModule mod do continue
    if mod == `FMS then
      fail s!"{name} is declared in the root module FMS, which must only import (scripts/kernel-replay.sh --modules does not replay it)"
    match info with
    | .axiomInfo _ => fail s!"{name} is an axiom declared in {mod}"; continue
    | .defnInfo _ | .opaqueInfo _ =>
      if let some st := stmtConclusion? info.type then
        fail s!"{name} is a definition, not a theorem, whose type concludes {st}"
      continue
    | .thmInfo _ => pure ()
    | _ => continue
    let some stmt := stmtConclusion? info.type | continue
    -- Only a bare statement constant counts as a conclusion (no arguments).
    unless info.type.getForallBody.isConst do
      fail s!"{name} concludes {stmt} applied to arguments"; continue
    let mut ty := info.type
    let mut hyps : Array Name := #[]
    let mut uses : Array Name := #[]
    let mut bad : Array String := #[]
    while ty.isForall do
      let .forallE bn d b bi := ty | break
      let mut ok := false
      if bi == .default && !b.hasLooseBVars then
        if let .const h _ := d then
          if moduleOf? env h == some `FMS.Hypotheses then
            if let some (.inductInfo iv) := env.constants.find? h then
              if iv.numIndices == 0 && iv.ctors.length == 1 && !iv.isRec then
                hyps := hyps.push h; ok := true
          else if frozenSet.contains h then
            uses := uses.push h; ok := true
      unless ok do bad := bad.push s!"{bn} : {d}"
      ty := b
    unless frozenSet.contains stmt do fail s!"{name} proves {stmt}, which is not frozen"
    unless bad.isEmpty do
      fail s!"{name} concludes {stmt} under premises that are neither FMS.Hypotheses structures nor frozen statements: {bad}"
    let axs ← axiomsOf env name
    for a in axs do
      if !allowedAxioms.contains a then
        fail s!"{name} depends on the non-standard axiom {a}"
      else if !((moduleOf? env a).any (`Init).isPrefixOf) then
        fail s!"{name} depends on {a}, which is not declared in Lean's Init"
    nThm := nThm + 1
    let kind := if uses.isEmpty then "PROOF" else "INTERMEDIATE"
    IO.println s!"{kind} {name} : {stmt} axioms={axs.toList} assumes={hyps.toList} uses={uses.toList}"
    if uses.isEmpty && bad.isEmpty then covered := covered.insert stmt
  -- (5) coverage.
  for f in frozen do
    unless covered.contains f do
      fail s!"frozen statement {f} has no proof (a theorem concluding it whose premises are all FMS.Hypotheses structures)"
  IO.println s!"audited {nThm} theorems for {frozen.size} frozen statements"

end FMSAudit

def main (args : List String) : IO UInt32 := do
  let [frozen] := args | do
    IO.eprintln "usage: fms-audit <path to FMS/Statements/FROZEN>  (run under `lake env`)"
    return 2
  let ((), s) ← (FMSAudit.run frozen).run {}
  if s.failures.isEmpty then
    IO.println "fms-audit: OK"
    return 0
  else
    IO.println s!"fms-audit: FAILED ({s.failures.size} problems)"
    return 1
