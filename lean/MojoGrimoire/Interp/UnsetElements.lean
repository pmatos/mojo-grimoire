import MojoGrimoire.Interp.ListMethods

/-!
Elements of a list that hold no value (#1226): those that
`List[T](unsafe_uninit_length=n)` and `resize(unsafe_uninit_length=n)` make room for. The
list counts them among its elements and moves them as it does any other, a program gives
each its value later, and reading one before that is not defined.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The end of what stands for the element or the field `s` that holds no value. It does
nothing for one that needs no destruction, and that of any other is not defined. -/
def endUnset (s : Name) : EvalM Unit :=
  if s == someBytes then pure () else
  if s == unsetName then throw (.outside "the end of an element that holds no value") else
  stuck s!"unknown struct {s}"

/-- The call of the method `m`, which the struct `s` does not have: one of an element that
holds no value is not defined. -/
def unsetMethod {α : Type} (s m : Name) : EvalM α :=
  if s == someBytes || s == unsetName then throw (.outside "a method of an element that holds no value")
  else stuck s!"unknown method {m}"

/-- Gives the list at `r`, of the type `t`, the length that is the one
argument in `args`, as `resize` does, but that the new elements hold no value. The fuel
left bounds how many there are, `drop` destroys those that go, and `move` moves the
elements when the room changes. -/
def resizeUnset (prog : Program) (fuel : Nat) (drop : Value → EvalM Unit) (move : Option (Value → EvalM Value))
    (t : Option Ty) (r : Ref) (args : EvalM (List Arg)) : EvalM Unit := do
  let [.value k] ← args | stuck "resize without a length"
  let k ← asInt k
  if k < 0 then fail .indexOutOfBounds
  let n := k.toNat
  let .list es cap ← readRef r (elements := false) | stuck "resize on a value that is not a list"
  if n < es.length then
    writeRef r (.list (es.take n) cap)
    (es.drop n).forM drop
  else if es.length < n then
    if fuel < n - es.length then fail .outOfFuel
    withMoves move r "resize" [.int k] do
      let .list es cap ← readRef r (elements := false) | stuck "resize on a value that is not a list"
      let unset := unsetOf prog (← get).trivial.get fuel (Interp.seqElem (t.getD .unknown))
      writeRef r (.refilled es cap (es.pushMany (n - es.length) unset) (grownCapacity cap n))

end MojoGrimoire.Interp
