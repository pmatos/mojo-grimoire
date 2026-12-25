import MojoGrimoire.Parse.Compared
import MojoGrimoire.Parse.Conversion
import MojoGrimoire.Parse.PointerInfer
import MojoGrimoire.Parse.Outside
import MojoGrimoire.Parse.TupleValues
import MojoGrimoire.Parse.VariantValues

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

/-- A name has a size, so a place is larger than the one its field is of. -/
theorem sizeOf_name_pos (f : Name) : 0 < sizeOf f := by
  cases f; simp only [String.ofByteArray.sizeOf_spec]; omega

/-- An expression has a size, so a place is larger than the one its index is of. -/
theorem sizeOf_expr_pos (e : Expr) : 0 < sizeOf e := by
  cases e <;> simp <;> omega

/-- The place and its type, with the receiver's choice of getter.
An integer result alone cannot distinguish a range read from an
integer lane or an element of a list. -/
structure InferredPlace where
  place : Place
  ty : Option Ty
  computed : Bool

/-- The place `p` read as a view, when its type names the view's origin
(`shownView`). -/
def InferredPlace.shown (p : InferredPlace) : InferredPlace :=
  if p.ty.any isHeldView then
    let (e, t) := shownView (.place p.place, p.ty)
    ⟨.deref "$refHeld" e, t, false⟩
  else p

/-- The place `p` of the type `t`, or, for a deque, the list that holds its
elements, which a subscript of the deque reads. -/
def dequeEntries (prog : Program) (p : Place) (t : Option Ty) : Place × Option Ty :=
  match (t.filter isDequeTy).bind (sequenceType? prog) with
  | some u => (.field p entriesField, some (.list u))
  | none => (p, t)

/-- The location `x` that the value `e` names, inferred as `r`: the place
itself when `e` is one. The temporary that holds a literal list has the
type of the literal (`Elab.valueRootTy`). -/
def valuePlace (x : Name) (r : Expr × Option Ty) : InferredPlace :=
  match r with
  | (.place p, t) => ⟨p, t, false⟩
  | (.list .unknown es, some u) => ⟨.deref x (.list u es), some u, false⟩
  | (a, t) => ⟨.deref x a, t, false⟩

/-- Infer the index using the receiver's type once. A range uses
the generic index parameter. A String also keeps the index's own
type, so `[0]` cannot become an integer index in an assignment.
During the subset walk a type-shaped index already known to be
invalid (#232) yields no integer to exclude a later loop. An element of
a tuple is a field (`tupleElement`), the value of a variant the element of a
hidden list (`variantPlace?`), that of a deque the element of the list that
holds them (`dequeEntries`), and the place after a pointer a method's
(`offsetPlaceOf`). -/
def TyEnv.rangeRead (env : TyEnv) (prog : Program) (p : Place) (t : Option Ty)
    (infer : Ty → Expr) : InferredPlace :=
  let (p, t) := dequeEntries prog p t
  if let some (q, u) := tupleElement prog p t infer then ⟨q, u, false⟩ else
  if let some (q, u) := variantPlace? prog p t (Thunk.mk fun _ => infer .unknown) then ⟨q, u, false⟩ else
  if let some (u, _) := (t.filter namesPlaces).bind pointerTy? then ⟨offsetPlaceOf p (infer .int), some u, false⟩ else
  let (result, computed) := env.indexInfo t
  let i := infer (if computed || t == some .string || t.any isTupleTy then .unknown else .int)
  let result := match p, i with
    | .var x, .list u [] =>
      if computed && env.invalidRange.isSome && bindsSourceName (typeName u) x &&
          (typeNameError prog u).isSome then env.invalidRange else result
    | _, _ => result
  ⟨.index p i, result, computed⟩

/-- Whether the place `p` has a subscript or a call in it, so that it is found
once: later it could be another place. -/
def foundOnce : Place → Bool
  | .var _ => false
  | .index .. | .deref .. => true
  | .field p _ | .transferred p => foundOnce p

/-- The name of the place that a member of a type is, a value with no other
name. A place whose name starts so is one of a source program. -/
def typeMemberMark : Name := "$refmember"

/-- The place of the value that `typeMember` gives for `p`, if it does: that of
a temporary, which has no other name. -/
def TyEnv.memberPlace (prog : Program) (env : TyEnv) (p : Place) : Option InferredPlace := do
  let (e, t) ← env.typeMember prog p
  pure ⟨.deref typeMemberMark e, t, false⟩

/-- The number `n` of elements of the array `p`, `p.length` (#1332). The type
alone gives it, so that a variable or a field is not read. A call or a subscript
on the way to `p` still runs. -/
def lengthPlace (p : Place) (n : Int) : InferredPlace :=
  ⟨.deref typeMemberMark (if foundOnce p then .call "len" [.place p] else .num (.ofInt (.int .int) n)), some .int, false⟩

/-- A subscript of a range produces a value, including where a
reference is expected. Its getter has no setter and no origin. So does a
member of a type (`memberPlace`). -/
def InferredPlace.read (p : InferredPlace) : Expr :=
  match p.place with
  | .index q i => if p.computed then .method q "__getitem__" [i] else .place p.place
  | .deref x e => if x == typeMemberMark then e else .place p.place
  | _ => .place p.place

/-- The annotation `range` on a range value names the overloaded
function unless the program declares that name itself (#934). -/
def TyEnv.rangeAnnotation (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  builtinRange prog "range" && ((env.leafTy prog e).bind rangeType?).isSome

/-- Passing a range to a parameter annotated with the overloaded name. -/
def TyEnv.rangeArgOutside (prog : Program) (env : TyEnv) (prm : Option Param)
    (a : Expr) : Option String := do
  let some param := prm | none
  guard (param.ty == .struct "range" && env.rangeAnnotation prog a)
  return outsideRange

/-- Reversal has a distinct iterator type (#1387). A direct malformed argument of
`reversed` stays with that operation. Earlier errors of
a bound range stay visible. A program's own functions keep their
signatures. -/
def TyEnv.rangeCallOutside (prog : Program) (env : TyEnv) (f : Name)
    (args : List Expr) : Option String :=
  let rangeArg (e : Expr) :=
    let t := env.leafTy prog e
    (t.bind rangeType?).isSome || (t.isSome && t == env.invalidRange &&
      match e with
      | .call .. => true
      | .method p .. => ((env.placeTy prog p).bind rangeType?).isSome
      | _ => false)
  if f == "reversed" && (env.lookup f).isNone && builtinName prog f &&
      args.any rangeArg then some outsideRange
  else none

/-- Reversal and the private counts (#1387), tuple bounds (#1332)
and a bare method name remain outside the subset. A bare `__len__`
retains the range length diagnostic. -/
def rangeMemberOutside (r : RangeType) (m : Name) (call : Bool) : Option String :=
  if (!call && m == "__len__") || m == "__reversed__" ||
      (r.form == .strided && ["_signed_count", "_unsigned_count"].contains m) then
    some outsideRange
  else if m == "bounds" || (!call && boundRangeMethod m) then
    some s!"the range member `{m}`"
  else none

end MojoGrimoire.Parse
