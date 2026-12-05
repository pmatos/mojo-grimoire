import MojoGrimoireCheckImports

/-!
The facts that the pinned-statement check compares with its manifest
(`docs/decisions/lean-model-trust.md#pinned-statements`). For each name in
the file that `PINNED_NAMES` names, one per line, it writes to the file that
`PINNED_OUT` names a JSON object whose keys are the names and whose values
are either `null`, for a name that is not a declaration, or an object with:

* `fingerprint`: a hash of what the declaration says, in decimal digits;
* `source`: for a theorem, its statement as Lean prints it, since its proof
  may change freely; for any other declaration, its text in its file, doc
  comment included;
* `file` and `line`: where it is, from the repository's root.

`scripts/check_pinned_statements.sh` runs the copy of this file that the
base commit holds, from `lean/` after `scripts/build-lean.sh`, so that a PR
cannot change how it is judged.

The fingerprint is the one that the spec pins
(`docs/spec/MojoSpecSite/Fingerprint.lean`), copied here so that the judge
depends on nothing outside this file and the built model: a theorem's
statement; a definition's type and body, with the helpers that Lean
generates to hold part of the body (recursion, case splits, matchers); an
inductive type's type, constructors and structure field defaults. A
proof's text never counts, nor a definition that the declaration only
names: pin that one too.
-/

open Lean

namespace PinnedStatements

/-- Whether `c` is a definition that Lean generated to hold part of another. -/
def isHelper (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.defnInfo _) =>
    Meta.isMatcherCore env c || match c with
      | .str _ s => s.startsWith "_"
      | _ => false
  | _ => false

/-- The helpers that `e` uses, then those that theirs use. -/
def helpers (env : Environment) (e : Expr) : Array Name := Id.run do
  let mut found : Array Name := #[]
  let mut seen : NameSet := {}
  let mut next := #[e]
  while !next.isEmpty do
    let mut later := #[]
    for v in next do
      for c in v.getUsedConstants do
        if !seen.contains c && isHelper env c then
          seen := seen.insert c
          found := found.push c
          if let some (.defnInfo d) := env.find? c then
            later := later.push d.value
    next := later
  return found

/-- The hash of the body `e` with the type and value of each of its helpers. -/
def bodyHash (env : Environment) (e : Expr) : UInt64 :=
  (helpers env e).foldl (init := hash e) fun h c =>
    match env.find? c with
    | some ci => mixHash h (mixHash (hash ci.type) (ci.value?.map hash |>.getD 0))
    | none => h

/-- The hash of what `n` says, or none when it is not a declaration. -/
def declHash (env : Environment) (n : Name) : Option UInt64 := do
  let ci ← env.find? n
  let base := hash ci.type
  match ci with
  | .defnInfo v => return mixHash base (bodyHash env v.value)
  | .opaqueInfo v => return mixHash base (bodyHash env v.value)
  | .inductInfo v =>
    let withCtors := v.ctors.foldl (init := base) fun h c =>
      match env.find? c with
      | some cc => mixHash h (mixHash (hash c) (hash cc.type))
      | none => mixHash h (hash c)
    let fields := if isStructure env n then getStructureFields env n else #[]
    return fields.foldl (init := withCtors) fun h f =>
      match env.find? (n ++ f ++ `_default) with
      | some (.defnInfo d) => mixHash h (mixHash (hash f) (hash d.value))
      | _ => h
  | _ => return base

/-- The text between two positions of a file's lines, which count from 1,
and whose columns count characters. -/
def slice (lines : Array String) (start stop : Position) : String := Id.run do
  let mut out : Array String := #[]
  for i in [start.line - 1 : stop.line] do
    let line := lines[i]?.getD ""
    let fromCol := if i + 1 == start.line then start.column else 0
    let toCol := if i + 1 == stop.line then stop.column else line.length
    out := out.push ((line.drop fromCol).take (toCol - fromCol)).toString
  return "\n".intercalate out.toList

end PinnedStatements

open PinnedStatements Elab Command in
#eval show CommandElabM Unit from do
  let some namesFile ← IO.getEnv "PINNED_NAMES" | throwError "PINNED_NAMES is not set"
  let some outFile ← IO.getEnv "PINNED_OUT" | throwError "PINNED_OUT is not set"
  let env ← getEnv
  let names := (← IO.FS.lines namesFile).filter (!·.isEmpty) |>.map (·.toName)
  let mut entries : Array (String × Json) := #[]
  for n in names do
    match declHash env n with
    | none => entries := entries.push (n.toString, Json.null)
    | some h =>
      let some idx := env.getModuleIdxFor? n
        | throwError "{n} is declared in no module"
      let some mod := env.header.moduleNames[idx.toNat]?
        | throwError "{n} has no module name"
      let path := "lean/" ++ "/".intercalate (mod.components.map (·.toString)) ++ ".lean"
      let some ranges ← findDeclarationRanges? n
        | throwError "{n} has no declaration range"
      let some ci := env.find? n | throwError "{n} is not a declaration"
      let source ← if ci.isTheorem then
          let type ← liftTermElabM (Meta.ppExpr ci.type)
          pure s!"theorem {n} :\n  {type}"
        else
          pure (slice (← IO.FS.lines ("../" ++ path)) ranges.range.pos ranges.range.endPos)
      entries := entries.push (n.toString, Json.mkObj [
        ("fingerprint", toString h), ("source", source), ("file", path),
        ("line", ranges.selectionRange.pos.line)])
  IO.FS.writeFile outFile ((Json.mkObj entries.toList).pretty ++ "\n")
