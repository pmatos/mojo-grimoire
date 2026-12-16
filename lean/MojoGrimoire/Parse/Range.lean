import MojoGrimoire.Parse.Compared
import MojoGrimoire.Parse.Outside

/-!
The subscript of a range, and the remaining uses of
a range outside the subset while #239 and its dependencies are open.
Use the types of the places in scope, so a user-defined name or method
retains its own meaning.

The standard library's `range` expects an `Int` for each bound (#121).
Its getter takes an index with no expected type. In particular, a
singleton list literal stays a literal and fails the conversion to the
index parameter. Transferring the result or passing it by reference
still calls the getter (#239).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The place and its type, with the receiver's choice of getter.
An integer result alone cannot distinguish a range read from an
integer lane or an element of a list. -/
structure InferredPlace where
  place : Place
  ty : Option Ty
  computed : Bool

/-- Infer the index using the receiver's type once. A range uses
the generic index parameter, with no conversion to `Int` up front.
During the subset walk a type-shaped index already known to be
invalid (#232) yields no integer to exclude a later loop. -/
def TyEnv.rangeRead (env : TyEnv) (prog : Program) (p : Place) (t : Option Ty)
    (infer : Ty → Expr) : InferredPlace :=
  let (result, computed) := env.indexInfo t
  let i := infer (if computed then .unknown else .int)
  let result := match p, i with
    | .var x, .list u [] =>
      if computed && env.invalidRange.isSome && bindsSourceName (typeName u) x &&
          (typeNameError prog u).isSome then env.invalidRange else result
    | _, _ => result
  ⟨.index p i, result, computed⟩

/-- A subscript of a range produces a value, including where a
reference is expected. Its getter has no setter and no origin. -/
def InferredPlace.read (p : InferredPlace) : Expr :=
  match p.place with
  | .index q i => if p.computed then .method q "__getitem__" [i] else .place p.place
  | _ => .place p.place

/-- A field of a range constructed with one or two arguments. Writes
to these fields can make traversal cross the signed boundary, where
different builds of the pin disagree (#239). Reads and replacement of
the whole range are independent of these writes. -/
def TyEnv.unitRangeField (prog : Program) (env : TyEnv) : Place → Bool
  | .index p _ | .transferred p => env.unitRangeField prog p
  | .field p f =>
    ((env.placeTy prog p).bind rangeType?).any fun r =>
      r.form != .strided && r.fields.any (·.1 == f)
  | .var _ | .deref .. => false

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

/-- Length needs the remaining count (#239). Reversal has a
distinct iterator type (#1387). A direct malformed argument of
`reversed` stays with that operation. Earlier errors of
a bound range stay visible. A program's own functions keep their
signatures. -/
def TyEnv.rangeCallOutside (prog : Program) (env : TyEnv) (f : Name)
    (args : List Expr) : Option String :=
  let rangeArg (e : Expr) :=
    let t := env.leafTy prog e
    (t.bind rangeType?).isSome || (f == "reversed" && t.isSome && t == env.invalidRange &&
      match e with
      | .call .. => true
      | .method p .. => ((env.placeTy prog p).bind rangeType?).isSome
      | _ => false)
  if (f == "reversed" || f == "len") && (env.lookup f).isNone && builtinName prog f &&
      args.any rangeArg then some outsideRange
  else none

/-- The outstanding members of a range: length (#239), reversal and
the private counts with their type constraints (#1387),
tuple bounds (#1332),
and a bare method name. An unknown member still reports its own error. -/
def rangeMemberOutside (r : RangeType) (m : Name) (call : Bool) : Option String :=
  if ["__len__", "__reversed__"].contains m ||
      (r.form == .strided && ["_signed_count", "_unsigned_count"].contains m) then
    some outsideRange
  else if m == "bounds" || (!call && boundRangeMethod m) then
    some s!"the range member `{m}`"
  else none

end MojoGrimoire.Parse
