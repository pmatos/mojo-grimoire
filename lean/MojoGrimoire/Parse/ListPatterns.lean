import MojoGrimoire.Core.Conditional
import MojoGrimoire.Core.Pattern
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Parse.Slices
import MojoGrimoire.Parse.TupleValues

/-!
The parts of a sequence that a list pattern has patterns for (#1810).

A list pattern `[p, *m, q]` asks for the length first, then takes the elements
before `*` by their index from the start, and those after it by their index from
the end. The name after `*` stands for what the slice between them gives: a
view of the elements of a list, or what the getter of a struct makes of it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of the elements of a value of the type `t`, if a list pattern
can match one: a list, an array, a view, a range, a number, which is a vector of
one lane and so a sequence of itself, or a struct that is `Sized` and has a
subscript. -/
def sequenceElement? (prog : Program) (t : Ty) : Option Ty :=
  if let some r := rangeType? t then some r.elem else
  match t with
  | .list u | .array u _ | .listIter u (.view _) => some u
  | .int | .num _ => some t
  | .struct _ => do
    guard (conformsTo prog t "Sized" && (declaredMethod prog (some t) "__len__").isSome)
    let (_, fd) ← declaredMethod prog (some t) "__getitem__"
    pure fd.result
  | _ => none

/-- What is wrong with a list pattern for a value of the type `t` that is no
sequence, in a statement or in a `case`. -/
def sequenceFault (prog : Program) (statement : Bool) (t : Ty) : CaseFault :=
  if statement && (tupleTypes? prog t).isSome then .member (typeName t) "__getitem__"
  else if !(t matches .struct _) || !conformsTo prog t "Sized" then .pattern "a list pattern for a value that is no sequence"
  else if statement then .member (typeName t) "__getitem__" else .unindexed (typeName t)

/-- Whether a sequence of the type `t` has slices: a number, a range and a vector
have none. -/
def hasSlices (t : Ty) : Bool :=
  !(t matches .int | .num _) && (rangeType? t).isNone && t.vector?.isNone

/-- The length of the sequence of the type `t` at `p`. -/
def lengthOf (p : Place) (t : Ty) : Expr :=
  if t matches .int | .num _ then .int 1 else
  if t matches .struct _ && (rangeType? t).isNone then .method p "__len__" [] else .call "len" [.place p]

/-- The place of the element `i` of the `n` that a list pattern has around
its `*`, which is the `star`th, of the sequence at `p`: from the end when it
is after that. Nothing reads one that an array is too short for, since the
length is asked first, so any place of the type stands for it. `length` gives
the length of the sequence. -/
def patternElement (p : Place) (t : Ty) (star : Option Nat) (n i : Nat) (length : Expr := lengthOf p t) : Place :=
  if star.all (i < ·) then
    let short : Bool := match t with
      | .array _ size => size ≤ i
      | .int | .num _ => i != 0
      | _ => false
    .index p (.int (if short then 0 else i))
  else .index p (.binary .sub length (.int (n - i)))

/-- The end of what the `*` of a list pattern takes from a sequence of the length
`length`, where `after` patterns come behind it: none has no end. -/
def restStop (length : Expr) (after : Nat) : Option Expr :=
  if after == 0 then none else some (.binary .sub length (.int after))

/-- The value of the part `r` of the sequence of the type `t` at `p`. The getter
of a struct gets the slice as an index, which chooses among several getters. -/
def _root_.MojoGrimoire.Core.Rest.value (t : Ty) (p : Place) (r : Rest) : Expr :=
  if t matches .struct _ then .place (.index p (.call "Slice" [.int r.start, r.stop.getD (.call noneCall [])]))
  else sliceCall p (some (.int r.start)) r.stop none

/-- What the `*` of a list pattern with `before` patterns before it and `after`
behind it takes from the sequence of the type `t` at `p`. -/
def restValue (p : Place) (t : Ty) (before after : Nat) (length : Expr := lengthOf p t) : Expr :=
  Rest.value t p ⟨before, restStop length after⟩

/-- What the name `x` stands for after the `*` of a list pattern (`restValue`). -/
def restPart (p : Place) (t : Ty) (x : BindingKind × Nat) (before after : Nat) : Part :=
  { index := x.2, kind := x.1, place := p, ty := t, element := false, rest := some ⟨before, restStop (lengthOf p t) after⟩ }

/-- A reference to the place `e`, of the type `t`, through which it may not
change. A view has no name that a program could write (#1820), so the
reference to one is that to its place. -/
def fixedPlace (t : Ty) (e : Expr) : Expr :=
  if t matches .listIter _ (.view _) then e else .call (fixedName (Print.tyText t)) [e]

end MojoGrimoire.Parse
