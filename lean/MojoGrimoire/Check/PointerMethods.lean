import MojoGrimoire.Check.MethodSignature
import MojoGrimoire.Check.PointerTypes

/-!
The methods of a pointer (#1822), Mojo's `Pointer`: a small value that names
the place of one value, its target. `p[]` is that place, and `p[i]`, the
place `i` values further. A pointer moved by `unsafe_offset`, or by `+`, has the
origin of the one it was made of. The operator `-` takes two pointers. Pointers to values of one type
compare by their places, whatever their origins.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The method that makes a pointer to the value of a place, Mojo's
`Pointer(to=p)`. No program can write its name. -/
def pointerMaker : Name := "$pointer"

/-- The method of the place `p[i]` of a pointer. -/
def offsetPlace : Name := "$offset"

/-- The type of a pointer to what is passed for the parameter `x`, a value of
type `t`: it may change the value when that can change. -/
def pointerTo (t : Ty) (x : Name) (steps : List OriginStep := []) : Ty :=
  .listIter t (.pointer (.same [x]) (.parts [⟨x, steps⟩]))

/-- A parameter `x` that takes a pointer to a value of type `t`, of any
origin, and only its place. -/
def anyPointer (t : Ty) (x : Name) : Param :=
  ⟨.read, x, .listIter t (.pointer .reading (.parts [⟨openRoot x, []⟩]))⟩

/-- The method `pointerMaker` of a value of type `t`. -/
def pointerMakerSig (t : Ty) : Signature :=
  ⟨some ⟨.ref, "self", t⟩, [], pointerTo t "self", none, false⟩

/-- The method that makes a view of what the view `s` shows one whose type names
its origin, as a field `Span[T, Self.o]` takes it. No program can write its
name, nor that of `heldShown`. -/
def viewHeld : Name := "$hold"

/-- The method of a view whose type names its origin that reads it as a view. -/
def heldShown : Name := "$shown"

/-- The method `viewHeld` of a view of elements of type `t`. -/
def viewHeldSig (t : Ty) : Signature :=
  ⟨some ⟨.ref, "self", heldViewTy t⟩, [],
    .listIter t (.held (.same ["self"]) (.parts [⟨"self", []⟩])), none, false⟩

/-- Whether the method `m` gives a place that a pointer names, or the view
that one whose type names its origin is. -/
def pointeeMethod (m : Name) : Bool := m == "__getitem__" || m == offsetPlace || m == heldShown

/-- The signature of the method `m` of a pointer to a value of type `t`,
called with `n` arguments, when `k` is a pointer's: none for a method that it
lacks. The place `p[]` is a part of no parameter: its origin is the
pointer's own (`pointeeMethod`). -/
def pointerMethod (t : Ty) (k : ListTraversal) (m : Name) (n : Nat) : Option Signature :=
  let self := Ty.listIter t k
  let read : Param := ⟨.read, "self", self⟩
  match k, m with
  | .pointer .., "__getitem__" => if n == 0 then some ⟨some read, [], t, some ["self"], false⟩ else none
  | .pointer .., "$offset" => some ⟨some read, [⟨.read, "offset", .int⟩], t, some ["self"], false⟩
  | .pointer .., "unsafe_offset" | .pointer .., "__add__" =>
    some ⟨some read, [⟨.read, "offset", .int⟩], self, none, false⟩
  | .pointer .., "__sub__" => some ⟨some read, [anyPointer t "other"], .int, none, false⟩
  | .pointer _ o, "as_imm" => some ⟨some read, [], .listIter t (.pointer .reading o), none, false⟩
  | .pointer .., "copy" => some ⟨some read, [], self, none, false⟩
  | .pointer .., _ =>
    if ["__eq__", "__ne__", "__lt__", "__le__", "__gt__", "__ge__"].contains m then
      some ⟨some read, [anyPointer t "rhs"], .bool, none, false⟩
    else none
  | .held .., "$shown" => some ⟨some read, [], heldViewTy t, some ["self"], false⟩
  | .held .., "copy" => some ⟨some read, [], self, none, false⟩
  | _, _ => none

end MojoGrimoire.Check
