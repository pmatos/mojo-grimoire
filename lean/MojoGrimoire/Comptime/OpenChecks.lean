import MojoGrimoire.Comptime.Arguments

/-!
What a function type with parameters in brackets says is checked once, where the first
declaration names it (`tests/sweep/lambda-forms-types/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The value that stands for the parameter `p` of a function type, whose type is `t`. -/
def anyValue (p : CtParam) (t : Ty) : M Meaning := do
  let many := p.kind == .variadic
  let own := if many then Ty.list t else if t == lengthTy then .int else t
  let e ← if t == dtypeTy then pure (dtypeValue ("$" ++ p.name)) else symbolFor (unknownNorm own ("open " ++ p.name)) own
  pure (.value e (if many then .unknown else if t == lengthTy || t == dtypeTy then t else settledTy t))

/-- The name that the type `t` of a value in brackets is, when nothing declares it. -/
def undeclared? (t : Ty) : M (Option Name) := do
  let .struct x := t | return none
  let st ← get
  let isWord := x.toList.all fun c => c.isAlphanum || c == '_'
  let known := isStaticType x || (preludeType? x).isSome || (findStruct st.out x).isSome || (st.openTypes.lookup x).isSome
  let file := st.source
  let known := known || preludeNames.contains x || reservedNames.contains x || file.imported.contains x || file.funs.any (·.name == x) ||
    file.constants.any (·.name == x)
  pure (if isWord && !known && (← sourceStruct? x).isNone then some x else none)

/-- Reads all that the function type `k` of the program says: its parameters, with their
bounds and default values, its claims and the types of its arguments and of its result. -/
def readOpenType (r : Reader) (k : Name) : M Unit := do
  let some (sig, _, t, around) := (← get).openTypes.lookup k | return
  let mut names := around
  let scope (names : List (Name × Meaning)) : Scope := { names, within := declScope "", static := true }
  let plain := sig.params.filter (·.kind.byPosition)
  if let some p := (plain.dropWhile (·.default.isNone)).find? (·.default.isNone) then
    reject (scope names) (.invalidParameter p.name)
  let mut seen : List Name := []
  for p in sig.params do
    let sc := scope names
    if seen.contains p.name then reject sc (.duplicate p.name)
    seen := p.name :: seen
    let m ← match ← paramTy r sc p with
      | none =>
        let t := Ty.struct (← declareBounded "open" p.name (← boundsOf r sc p)).name
        pure (if p.kind == .variadic then .types p.name [t] ["0"] else .type t)
      | some t =>
        let opens := (← get).openTypes
        let isOpen := match t with
          | .struct l => (opens.lookup l).isSome
          | _ => false
        if let some x ← undeclared? t then reject sc (.unknownVariable x)
        if isOpen then pure (.type t) else anyValue p t
    if let some e := p.default then let _ ← argumentFor r sc sc p e
    names := (p.name, m) :: names
  let sc := scope names
  -- What a reading marks as wrong is the error of the type.
  let refuse (x : Name) : M Unit := do if let some why := (← get).marks.lookup x then reject sc why
  let mut facts := []
  for c in sig.claims do
    for x in exprUses [] c do if (sc.names.lookup x).isNone then
      if let some x ← undeclared? (.struct x) then reject sc (.unknownVariable x)
    let c ← r.expr sc c
    if let some (.call x _) := markIn? [c] then refuse x
    facts := facts ++ [← conditionClaim c]
  let .fn ps res _ := t | return
  if badOrderInParams false ps then reject sc (.invalidType (.struct k))
  -- The types may rely on what the type claims.
  let sc ← withFacts r sc facts
  for u in ps.types ++ [res] do
    for x in Ty.structNames u do if (sc.names.lookup x).isNone then
      if let some x ← undeclared? (.struct x) then reject sc (.unknownVariable x)
    (Ty.structNames (← r.ty sc u)).forM refuse

/-- The error of the function type `k`, when it is one with parameters in brackets that nothing has
checked yet. -/
def openTypeError? (r : Reader) (k : Name) : M (Option CheckError) := do
  let st ← get
  let key := "$type " ++ k
  if !st.checking || (st.openTypes.lookup k).isNone || (st.checkers.lookup key).isSome then return none
  modify fun st => { st with checkers := (key, "") :: st.checkers }
  match (readOpenType r k).run st with
  | .ok _ => pure none
  | .error (.rejected why) => pure (some why.error)
  | .error e => throw e

end MojoGrimoire.Comptime
