import MojoGrimoire.Check.MethodSignature
import MojoGrimoire.Check.TextIters
import MojoGrimoire.Core.TextView

/-!
The methods of a view (#1225), Mojo's `Span`: a small value that names
consecutive elements of a list or an array, its origin, and holds none of
them. A copy of a view is a view of the same elements. A contiguous slice
of a view is a view of the same origin, which no longer depends on the view
it was taken from.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The name of the parameter of a String's `join`, which is a view of the whole list that it is given. -/
def joinedParam : Name := "$elems"

/-- Whether an argument passed to `prm` counts by what it can change: one passed as a view of a list. -/
def takesView (prm : Param) : Bool := isView prm.ty || prm.name == joinedParam

/-- The convention that an argument passed to the parameter `prm` counts as
passed by, when it `changes` what it shows: a view that can change its
elements is an access that may change them, unless the parameter's type says
that it only reads. -/
def viewConv (prm : Param) (changes : Bool) : Conv :=
  if changes && prm.name == joinedParam then .mutable else match prm.ty with
  | .listIter _ (.view a) => if changes && a != .reading then .mutable else .read
  | _ => prm.conv

/-- The error of passing a view to the parameter `prm`, whose type says that
it changes its elements, unless the view `changes` them. -/
def viewMisfit (prm : Param) (changes : Bool) : Option CheckError :=
  match prm.ty with
  | .listIter t (.view .changing) => if changes then none else
      some (.typeMismatch prm.ty (.listIter t (.view .reading)))
  | _ => none

/-- The source name of the method `m` of a view, whose name records with
`$list` that its argument is a list. -/
def viewMethodName (m : Name) : Name :=
  if m.endsWith "$list" then (m.dropEnd 5).toString else m

/-- Whether the method `m` of a view changes the elements that it shows. -/
def changesView (m : Name) : Bool :=
  ["fill", "reverse", "copy_from", "swap_elements", "unsafe_swap_elements"].contains (viewMethodName m)

/-- Whether the method `m` of a view compares elements. -/
def searchesView (m : Name) : Bool :=
  ["__eq__", "__ne__", "__contains__"].contains (viewMethodName m)

/-- The error of the receiver of the method `m` that changes the elements of
a view of type `t`, unless it `changes` them. `reverse` is declared for
numbers. A `fill` reports its receiver as the constraint of its elements is
(`viewConstraint`). -/
def receiverMisfit (t : Ty) (m : Name) (changes : Bool) : Option CheckError :=
  match t with
  | .listIter u (.view _) =>
    if m == "fill" then none
    else if changes && (m != "reverse" || u matches .num _) then none
    else some (.typeMismatch (.listIter u (.view .changing)) t)
  | _ => none

/-- The signature of the method `m` of a view of elements of type `t`,
whose traversal is `k`: none when `k` is no view's, and for the methods
that a view has as any borrowed traversal does (`iteratorMethod`). A view
that only reads its elements is made of any (`$reading`, `Span(a)`). It has
a length, tests as true when it has an element, and is sliced as a list is,
but only without a step. It compares with a view, whose origin does not
matter, or a list. The methods that change its elements (`changesView`) take
it `read`, as they change no part of the view itself. -/
def viewMethod (t : Ty) (k : ListTraversal) (m : Name) : Option Signature :=
  let self := Ty.listIter t k
  let read : Param := ⟨.read, "self", self⟩
  if isTextSpan self && !["__iter__", "$moveIterator", "copy", "$reading"].contains m then none else
  match k, m with
  | .view _, "__iter__" | .view _, "$moveIterator" | .view _, "copy" =>
    some ⟨some { read with conv := .ref }, [], self, some ["self"], false⟩
  | .view _, "$reading" | .view _, "$walked" =>
    some ⟨some { read with name := fixedParam }, [], .listIter t (.view .reading), some [fixedParam], false⟩
  | .view _, "__len__" => some ⟨some read, [], .int, none, false⟩
  | .view _, "__bool__" => some ⟨some read, [], .bool, none, false⟩
  | .view _, "__contains__" => some ⟨some read, [⟨.read, "value", t⟩], .bool, none, false⟩
  | .view _, "__eq__" | .view _, "__ne__" =>
    some ⟨some read, [⟨.read, "rhs", .listIter t (.view .reading)⟩], .bool, none, false⟩
  | .view _, "__eq__$list" | .view _, "__ne__$list" =>
    some ⟨some read, [⟨.read, "rhs", .list t⟩], .bool, none, false⟩
  | .view _, "fill" => some ⟨some read, [⟨.read, "value", t⟩], .noneType, none, false⟩
  | .view _, "reverse" => some ⟨some read, [], .noneType, none, false⟩
  | .view _, "copy_from" =>
    some ⟨some read, [⟨.read, "other", .listIter t (.view .inferred)⟩], .noneType, none, false⟩
  | .view _, "copy_from$list" =>
    some ⟨some read, [⟨.read, "other", .list t⟩], .noneType, none, false⟩
  | .view _, "swap_elements" | .view _, "unsafe_swap_elements" =>
    some ⟨some read, [⟨.read, "a", .int⟩, ⟨.read, "b", .int⟩], .noneType, none, false⟩
  -- Those that inference rewrites, as they are when their arguments do not fit (`TyEnv.viewMethodCall`).
  | .view _, "__reversed__" => some ⟨some read, [], .listIter t .backward, none, false⟩
  | .view _, "as_imm" => some ⟨some read, [], .listIter t (.view .reading), none, false⟩
  | .view _, "unsafe_subspan" => some ⟨some read, [⟨.read, "offset", .int⟩, ⟨.read, "length", .int⟩], self, none, false⟩
  | .view _, "binary_search_by" => some ⟨some read, [⟨.read, "func", .unknown⟩], .struct (optionalName "Int"), none, false⟩
  | .view _, "$move_at" => some ⟨some read, [⟨.read, "i", .int⟩], .noneType, none, false⟩
  | .view _, "$swap_at" => some ⟨some read, [⟨.read, "i", .int⟩, ⟨.read, "j", .int⟩], .noneType, none, false⟩
  | .view _, "__getitem__" | .view _, "unsafe_get" => some ⟨some read, [⟨.read, "idx", .int⟩], t, none, true⟩
  | .view _, _ => contiguousMethod self t m
  | _, _ => none

end MojoGrimoire.Check
