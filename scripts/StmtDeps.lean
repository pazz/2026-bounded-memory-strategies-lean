import FMS
import Lean

/-!
# Statement dependency fingerprints (input for `scripts/stmt-deps.pl`)

Run by `scripts/check.sh` as `lake env lean scripts/StmtDeps.lean`. For every statement
`..._stmt` (a definition declared in a module `FMS` or `FMS.*`) this prints its dependency
closure, and for every constant in some closure an exact structural serialisation. The perl
script then hashes each serialisation with SHA-256 and each closure with SHA-256 of the
sorted `name digest` pairs. No Lean `Expr.hash` value enters a digest (it is only a hash-map
bucket key, with exact `Expr.equal` deciding), so collisions of `Expr.hash` (e.g. on large
literals) cannot hide a change.

Closure: start at the statement, follow every constant that occurs in the type, in the value
(definitions and opaque constants), in the constructors (inductive types) or as the inductive
type (constructors), unless its module comes from the toolchain or a manifest-pinned package
(decided by its module, not its name, so private names and declarations outside the `FMS`
namespace are followed). Theorems contribute their type and its dependencies, excluding
proof bodies. Constants from pinned modules (Lean core, Mathlib, etc.) are named,
with their universe arguments, but not unfolded: they are pinned by `lean-toolchain` and
`lake-manifest.json`.

Serialisation, per constant: its kind, its universe parameters (in order), the fields that
determine its meaning, and a hash-consed DAG of its `Expr`s in which every node is one line:
bound variables as de Bruijn indices, binder annotations (`(x)`, `{x}`, `[x]`, `⦃x⦄`)
included, binder names omitted (alpha-equivalence), metadata omitted, literals exact,
constants with their full name and universe levels.

Lines printed:
* `CONST <name> <length>` followed by one line with the serialisation;
* `STMT <name> <dep> <dep> ...` (the closure, including the statement itself);
* `NODEF <name>` for a project-owned closure constant whose value is unavailable
  (check.sh fails on this, since the fingerprint would then miss its body);
* `BADSTMT <name> ...` for a project-owned constant whose last name component ends in
  `_stmt` but which is not a definition `FMS.Statements.<name>` declared in a module
  `FMS.Statements.*` (check.sh fails on this: it could pass for a frozen statement);
* `RENAMECLASH <name> ...` (only with `FMS_RENAME_INVERSE`, see below; check.sh fails on
  this);
* `DONE <number of statements>` as the last line.

Renaming (`scripts/check.sh --rename`): if the environment variable `FMS_RENAME_INVERSE`
names a file of lines `OLD NEW` (normalised by `scripts/rename-map.py`), every
project-owned constant name is serialised with each component NEW replaced by OLD,
everywhere it occurs (headers, constants in expressions, projections, constructor and
recursor lists, closure lists). The fingerprints are then those of the statements under
their old names, comparable with FROZEN. Unset in every other mode.
-/

open Lean Elab Command

namespace FMSStmtDeps

/-- A dot starts each tagged component. Escape all non-identifier characters,
including the separators, as delimited decimal Unicode scalar values. -/
def serName : Name → String
  | .anonymous => "r"
  | .str p s => serName p ++ ".s" ++ String.join (s.toList.map fun c =>
      if c.isAlphanum || c == '_' || c == '\'' then c.toString else s!"%{c.toNat}%")
  | .num p n => serName p ++ s!".n{n}"

def serNames (ns : List Name) := "[" ++ ",".intercalate (ns.map serName) ++ "]"

partial def serLevel : Level → String
  | .zero => "0"
  | .succ l => s!"S({serLevel l})"
  | .max a b => s!"M({serLevel a},{serLevel b})"
  | .imax a b => s!"I({serLevel a},{serLevel b})"
  | .param n => s!"P({serName n})"
  | .mvar m => s!"?({serName m.name})"

/-- Exact (binder-annotation-sensitive) equality as the hash-map key. -/
structure Key where
  e : Expr

instance : BEq Key := ⟨fun a b => a.e.equal b.e⟩
instance : Hashable Key := ⟨fun a => a.e.hash⟩

structure St where
  memo : Std.HashMap Key Nat := {}
  out : Array String := #[]

def bi : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

/-- Index of the DAG node of `e`, emitting nodes not seen before. Constant names are
serialised after the renaming `rn` (the identity except under `check.sh --rename`). -/
partial def ser (rn : Name → Name) (e : Expr) : StateM St Nat := do
  let ser := ser rn
  if let .mdata _ b := e then return ← ser b
  if let some i := (← get).memo[(⟨e⟩ : Key)]? then return i
  let line ← match e with
    | .bvar i => pure s!"B{i}"
    | .fvar f => pure s!"F{serName f.name}"
    | .mvar m => pure s!"V{serName m.name}"
    | .sort l => pure s!"S{serLevel l}"
    | .const n ls => pure s!"C{serName (rn n)}\{{",".intercalate (ls.map serLevel)}}"
    | .app f a => do let f ← ser f; let a ← ser a; pure s!"A{f},{a}"
    | .lam _ t b i => do let t ← ser t; let b ← ser b; pure s!"L{bi i}{t},{b}"
    | .forallE _ t b i => do let t ← ser t; let b ← ser b; pure s!"P{bi i}{t},{b}"
    | .letE _ t v b _ => do
        let t ← ser t; let v ← ser v; let b ← ser b; pure s!"Z{t},{v},{b}"
    | .lit (.natVal n) => pure s!"N{n}"
    | .lit (.strVal s) => pure s!"T{s.quote}"
    | .mdata _ b => do let b ← ser b; pure s!"D{b}"
    | .proj s i b => do let b ← ser b; pure s!"J{serName (rn s)},{i},{b}"
  let st ← get
  let i := st.out.size
  set { st with memo := st.memo.insert ⟨e⟩ i, out := st.out.push line }
  return i

/-- Serialisation of one constant (see the module docstring), with constant names renamed
by `rn`. -/
def serConst (rn : Name → Name) (ci : ConstantInfo) : String := Id.run do
  let ser := ser rn
  let serNames' (ns : List Name) := serNames (ns.map rn)
  let hdr := serNames ci.levelParams
  let (body, st) := (do
      let t ← ser ci.type
      match ci with
      | .defnInfo d =>
        let v ← ser d.value
        return s!"def {repr d.safety} type={t} value={v}"
      | .opaqueInfo d =>
        let v ← ser d.value
        return s!"opaque unsafe={d.isUnsafe} type={t} value={v}"
      | .thmInfo _ => return s!"theorem type={t}"
      | .axiomInfo d => return s!"axiom unsafe={d.isUnsafe} type={t}"
      | .quotInfo d => return s!"quot {serName (rn d.name)} type={t}"
      | .inductInfo d =>
        return s!"inductive params={d.numParams} indices={d.numIndices} all={serNames' d.all} " ++
          s!"ctors={serNames' d.ctors} rec={d.isRec} unsafe={d.isUnsafe} reflexive={d.isReflexive} " ++
          s!"nested={d.numNested} type={t}"
      | .ctorInfo d =>
        return s!"ctor induct={serName (rn d.induct)} cidx={d.cidx} params={d.numParams} " ++
          s!"fields={d.numFields} unsafe={d.isUnsafe} type={t}"
      | .recInfo d =>
        return s!"rec all={serNames' d.all} params={d.numParams} indices={d.numIndices} " ++
          s!"motives={d.numMotives} minors={d.numMinors} k={d.k} unsafe={d.isUnsafe} type={t}"
      : StateM St String).run {}
  return s!"{hdr} {body} | {";".intercalate st.out.toList}"

/-- Apply `f` to every string component of a name. -/
def mapComps (f : String → String) : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (mapComps f p) (f s)
  | .num p n => .num (mapComps f p) n

/-- The string components of a name. -/
def strComps : Name → List String
  | .anonymous => []
  | .str p s => s :: strComps p
  | .num p _ => strComps p

end FMSStmtDeps

open FMSStmtDeps in
elab "#fms_stmt_deps" : command => do
  let env ← getEnv
  let modOf (c : Name) : Option Name :=
    match env.getModuleIdxFor? c with
    | some idx => env.header.moduleNames[idx.toNat]?
    | none => none
  let some roots ← IO.getEnv "FMS_PINNED_LIBS" | throwError "missing pinned package paths"
  let core ← realPathNormalized (← getLibDir (← findSysroot))
  let pinned := (core.toString :: (roots.splitOn "\n").filter (!·.isEmpty)).map (· ++ "/")
  let mut owned : NameSet := {}
  for m in env.allImportedModuleNames do
    let path ← realPathNormalized (← findOLean m)
    unless pinned.any (fun root => path.toString.startsWith root) do
      owned := owned.insert m
  let projectOwned (c : Name) := (modOf c).any owned.contains
  -- `check.sh --rename`: serialise every project-owned constant under the inverse renaming
  -- (NEW -> OLD on name components), so that fingerprints can be compared with those
  -- recorded under the old names. Sound only if the inverse is injective on the constants
  -- serialised: no project-owned constant may still have an OLD component, and no renamed
  -- name may already exist; otherwise `RENAMECLASH` (check.sh refuses the renaming).
  let mut ren : NameMap Name := {}
  if let some path ← IO.getEnv "FMS_RENAME_INVERSE" then
    let mut inv : Std.HashMap String String := {}
    let mut old : Std.HashSet String := {}
    for line in (← IO.FS.readFile path).splitOn "\n" do
      match (line.splitOn " ").filter (!·.isEmpty) with
      | [] => pure ()
      | [o, n] => inv := inv.insert n o; old := old.insert o
      | _ => throwError "bad renaming map line {line}"
    if inv.isEmpty then throwError "empty renaming map"
    for (c, _) in env.constants.toList do
      unless projectOwned c do continue
      if (strComps c).any old.contains then
        IO.println s!"RENAMECLASH {serName c}: a project-owned constant still has an old name component"
        continue
      let c' := mapComps (fun s => inv.getD s s) c
      if c' != c then
        if env.contains c' then
          IO.println s!"RENAMECLASH {serName c}: renamed back to the existing constant {serName c'}"
        ren := ren.insert c c'
  let rn (c : Name) : Name := (ren.find? c).getD c
  let mut printed : NameSet := {}
  let mut nstmt := 0
  -- Every project-owned constant whose last component ends in `_stmt` must be a
  -- statement: a definition named `FMS.Statements.<name>`, declared in a module
  -- `FMS.Statements.*` (a file under FMS/Statements/). Anything else could pass for a
  -- frozen statement by its short name, so it is reported (and check.sh fails).
  let mut stmts : Array Name := #[]
  for (name, info) in env.constants.toList do
    let .str _ s := name | continue
    unless s.endsWith "_stmt" && projectOwned name do continue
    let modOk := match modOf name with
      | some m => (`FMS.Statements).isPrefixOf m && m != `FMS.Statements
      | none => false
    if name.getPrefix == `FMS.Statements && modOk && info matches .defnInfo _ then
      stmts := stmts.push name
    else
      IO.println s!"BADSTMT {serName name} (module {(modOf name).getD .anonymous}): a constant named \
        `..._stmt` must be a definition `FMS.Statements.<name>` in a file under FMS/Statements/"
  for name in stmts.qsort Name.lt do
    let mut seen : NameSet := {}
    let mut todo : Array Name := #[name]
    while 0 < todo.size do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := env.find? c | logError m!"unknown constant {c}"; continue
      let deps := ci.type.getUsedConstants ++
        (match ci with
         | .defnInfo v => v.value.getUsedConstants
         | .opaqueInfo v => v.value.getUsedConstants
         | .inductInfo v => v.ctors.toArray
         | .ctorInfo v => #[v.induct]
         | _ => #[])
      if ci matches .axiomInfo _ then IO.println s!"NODEF {serName c}"
      unless printed.contains c do
        printed := printed.insert c
        let s := serConst rn ci
        IO.println s!"CONST {serName (rn c)} {s.length}"
        IO.println s
      for d in deps do
        if projectOwned d && !seen.contains d then todo := todo.push d
    let names := (seen.toList.toArray.qsort Name.lt).toList.map (serName ∘ rn)
    IO.println s!"STMT {serName (rn name)} {" ".intercalate names}"
    nstmt := nstmt + 1
  IO.println s!"DONE {nstmt}"

#fms_stmt_deps
