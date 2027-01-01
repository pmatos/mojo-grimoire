import MojoGrimoire.Comptime.Claims
import MojoGrimoire.Comptime.EvaluatedCalls
import MojoGrimoire.Comptime.Meaning
import MojoGrimoire.Comptime.OpenForms

/-!
What a written type of a program with compile-time code is: the type with each name of
compile-time code in it replaced by what it stands for.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The type `t`, or for a `thin` function type with a `where` and no parameters the plain one that
its values have. No function has one whose claim is false. -/
def plainOpen (r : Reader) (sc : Scope) (t : Ty) : M Ty := do
  let .struct k := t | return t
  let some (sig, true, type, names) := (← get).openTypes.lookup k | return t
  if !sig.params.isEmpty then return t
  let own : Scope := { sc with names := names ++ sc.names, static := true }
  for c in sig.claims do
    let c ← r.expr own c
    let claim := claimOf (← get).table (joinChains (evaluatedCalls (← get).source c))
    if proved? sc.facts claim == some false then reject sc (.violatedConstraint t "where")
  r.ty own type

/-- One step of the reading of a type. -/
def tyStep (r : Reader) (sc : Scope) (t : Ty) : M Ty := do
  match t with
  | .struct s =>
    if s.startsWith "$" then return t
    if let some u := traitType? s then refuseTrait r sc t u
    -- The origins of a struct are no parameters of the copy (#1822).
    if let (b, o :: os) := heldParts s then
      if let some x := ownCopy? (← get) sc b (o :: os) then return .struct (withOrigins x (o :: os))
      return ← match ← r.ty sc (.struct b) with
        -- A mark of an error (`marked`) is no struct.
        | .struct x => pure (.struct (if x.startsWith "$" then x else withOrigins x (o :: os)))
        | t => pure t
    checkVariables r sc s
    match ← r.known sc (.var s) with
    | some (.type t) => plainOpen r sc t
    | some (.family ..) => reject sc (.invalidType t)
    | some (.types ..) => reject sc (.valueAsType s)
    | some (.value e _) => .struct <$> valueInType sc s e
    | some (.traits [k]) => .struct <$> (if isFunctionTrait k || isOpenFunction k then readTrait r sc k else pure (if isTypeExpression s then k else s))
    | some (.traits (k :: _)) => pure (if isTypeExpression s then .struct k else t)
    | none => unnamedType r sc t s
    | _ => pure t
  | .list u => .list <$> elementType <$> elementTy r sc u
  | .array u n => (.array · n) <$> elementType <$> elementTy r sc u
  | .listIter u k => (.listIter · k) <$> r.ty sc u
  | .fn ps u effect => do
    -- Such a function type has parameters in brackets, and no value has one.
    if (appliedGeneric? u).isNone && ps.types.any (leavesOpen (← get).source none) then reject sc (.arityMismatch "" 1 0)
    if let some e := tupleMisfit? t then reject sc e
    if let some x := packedTypes? t then
      if let some (.types _ ts _) ← r.known sc (.var x) then
        if ts.isEmpty && appliedGeneric? u == some "Variant" then reject sc (.violatedConstraint t "Variant")
        return .fn (.ofList (ts.map (none, .read, ·))) u effect
    let read := if (appliedGeneric? u).isSome then elementTy r sc else r.ty sc
    if let some params := (appliedGeneric? u).bind (openLibrary.lookup ·) then
      if ps.toList.length < params.length then reject sc (.arityMismatch "" params.length ps.toList.length)
    if let some g := appliedGeneric? u then checkCount r sc g ps.types
    let raised ← ps.raised.mapM (r.ty sc)
    let ps ← (← withoutPacks r sc ps.toList).mapM fun (x, c, t) => do pure (x, c, elementType (← read t))
    -- A range has no such name.
    if (appliedGeneric? u).isSome && ps.any (rangeType? ·.2.2 |>.isSome) then outside "a range as the argument of a type"
    functionTy r sc raised ps u effect
  | t => pure t

end MojoGrimoire.Comptime
