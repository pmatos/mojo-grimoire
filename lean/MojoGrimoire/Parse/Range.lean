import MojoGrimoire.Parse.Compared
import MojoGrimoire.Parse.Outside

/-!
The remaining uses of a range outside the subset while #239 and its
dependencies are open.
Use the types of the places in scope, so a user-defined name or method
retains its own meaning.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A field of a range constructed with one or two arguments. Writes
to these fields can make traversal cross the signed boundary, where
different builds of the pin disagree (#239). Reads and replacement of
the whole range are independent of that question. -/
def TyEnv.unitRangeField (prog : Program) (env : TyEnv) : Place → Bool
  | .index p _ | .transferred p => env.unitRangeField prog p
  | .field p f =>
    ((env.placeTy prog p).bind rangeType?).any fun r =>
      r.form != .strided && r.fields.any (·.1 == f)
  | .var _ => false

/-- A write through a place or a reference to that place. -/
def TyEnv.rangeWriteOutside (prog : Program) (env : TyEnv) (p : Place) : Option String :=
  if env.unitRangeField prog p then
    some "a write or reference to a field of a range with no explicit step"
  else none

/-- The annotation `range` on a range value names the overloaded
function unless the program declares that name itself (#934). -/
def TyEnv.rangeAnnotation (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  builtinRange prog "range" && ((env.leafTy prog e).bind rangeType?).isSome

/-- Passing a range to a parameter annotated with the overloaded name,
or passing an unstrided field by reference. -/
def TyEnv.rangeArgOutside (prog : Program) (env : TyEnv) (prm : Option Param)
    (a : Expr) : Option String := do
  let some param := prm | none
  if param.ty == .struct "range" && env.rangeAnnotation prog a then return outsideRange
  guard (param.conv == .mutable || param.conv == .ref)
  let .place p := a | none
  env.rangeWriteOutside prog p

/-- Length uses the count awaiting a ruling (#239). Reversal has a
distinct iterator type (#1387). The unsupported free functions include
a malformed range call directly in their arguments. Earlier errors of
a bound range stay visible. A program's own functions keep their
signatures. -/
def TyEnv.rangeCallOutside (prog : Program) (env : TyEnv) (f : Name)
    (args : List Expr) : Option String :=
  let iterator := f == "iter" || f == "next"
  let unsupported := iterator || f == "reversed"
  let rangeArg (e : Expr) :=
    let t := env.leafTy prog e
    (t.bind rangeType?).isSome || (unsupported && t.isSome && t == env.invalidRange &&
      match e with
      | .call .. => true
      | .method p .. => ((env.placeTy prog p).bind rangeType?).isSome
      | _ => false)
  if (unsupported || f == "len") && (env.lookup f).isNone && builtinName prog f &&
      args.any rangeArg then
    if iterator then some s!"a call of `{f}` on a range"
    else some outsideRange
  else none

/-- The outstanding members of a range: length (#239), reversal and
the private counts with their type constraints (#1387),
subscripts and the method that raises on exhaustion (#239), tuple bounds (#1332),
and a bare method name. An unknown member still reports its own error. -/
def rangeMemberOutside (r : RangeType) (m : Name) (call : Bool) : Option String :=
  if ["__len__", "__reversed__"].contains m ||
      (r.form == .strided && ["_signed_count", "_unsigned_count"].contains m) then
    some outsideRange
  else if getterName m == "__getitem__" then some outsideRangeIndex
  else if ["__next__", "bounds"].contains m || (!call && boundRangeMethod m) then
    some s!"the range member `{m}`"
  else none

end MojoGrimoire.Parse
