import MojoGrimoire.Interp.Loop

/-!
Access a range one element at a time, even when its size exceeds the
largest Mojo integer. Only building the list requires fuel for every
element (#1029).
-/

namespace MojoGrimoireTest.Interp.Range

open MojoGrimoire.Core MojoGrimoire.Interp

#guard IntRange.ofArgs [4] == some ⟨0, 4, 1⟩
#guard IntRange.ofArgs [4, 7] == some ⟨4, 7, 1⟩
#guard IntRange.ofArgs [7, 2, -2] == some ⟨7, 2, -2⟩
#guard (IntRange.ofArgs []).isNone
#guard (IntRange.ofArgs [0, 1, 2, 3]).isNone

-- Both directions exclude the end, whether or not a step lands on it.
#guard (IntRange.mk 1 7 3).length == 2
#guard (IntRange.mk 1 7 3).get? 2 == none
#guard (IntRange.mk 7 2 (-2)).get? 2 == some 3
#guard (IntRange.mk 7 2 (-2)).get? 3 == none
#guard (IntRange.mk 7 2 1).get? 0 == none
#guard (IntRange.mk 2 7 (-1)).get? 0 == none
#guard (IntRange.mk 2 7 0).get? 0 == none
#guard (IntRange.mk 7 7 (-1)).get? 0 == none

private def wide : IntRange := ⟨-2 ^ 63, 2 ^ 63 - 1, 1⟩
private def down : IntRange := ⟨wide.stop, wide.start, -1⟩

#guard wide.get? 0 == some wide.start
#guard wide.get? (wide.length - 1) == some (wide.stop - 1)
#guard wide.get? wide.length == none
#guard down.length == wide.length
#guard down.get? (down.length - 1) == some (wide.start + 1)
#guard down.get? down.length == none

-- A final step across an Int limit stops instead of wrapping (#1029).
#guard (IntRange.mk (wide.stop - 2) wide.stop 3).get? 1 == none
#guard (IntRange.mk 3 wide.start wide.start).get? 1 == some (wide.start + 3)
#guard (IntRange.mk 3 wide.start wide.start).get? 2 == none

-- The distance between the bounds is exactly 2^63 (D-0008).
#guard (IntRange.mk (-1) wide.stop wide.stop).get? 1 == some (wide.stop - 1)
#guard (IntRange.mk wide.stop (-1) wide.start).get? 0 == some wide.stop
#guard (IntRange.mk wide.stop (-1) wide.start).get? 1 == none

-- Load each argument from its value or its temporary. Only the literal narrows.
#guard ((rangeBounds [.value (.intLit (2 ^ 64 + 2)), .temp ⟨0, []⟩,
    .tempBack ⟨0, []⟩ ⟨1, []⟩]).run ⟨#[.int 9, .int 3], #[], 0, Thunk.mk fun _ => []⟩).1.toOption ==
    some ⟨2, 9, 3⟩

private def materialize (fuel : Nat) (r : IntRange) : Except Signal Value :=
  ((rangeList fuel r).run ⟨#[], #[], 0, Thunk.mk fun _ => []⟩).1

#guard rangeIntFits wide.start && rangeIntFits wide.stop
#guard !rangeIntFits (wide.start - 1) && !rangeIntFits (wide.stop + 1)
#guard materialize 0 ⟨0, 5, 0⟩ matches .ok (.list [] 0)
#guard materialize 3 ⟨7, 2, -2⟩ matches .ok (.list [.int 7, .int 5, .int 3] 3)
#guard materialize 2 ⟨7, 2, -2⟩ matches .error (.error .outOfFuel)
#guard materialize 1 ⟨wide.stop, wide.stop + 1, 1⟩ matches
  .ok (.list [.int 9223372036854775807] 1)
#guard materialize 2 ⟨wide.stop, wide.stop + 2, 1⟩ matches
  .ok (.list [.int 9223372036854775807, .int (-9223372036854775808)] 2)
#guard materialize 1 ⟨wide.start - 1, wide.start, 1⟩ matches
  .ok (.list [.int 9223372036854775807] 1)
#guard materialize 1 ⟨wide.stop, wide.stop + 2, 1⟩ matches .error (.error .outOfFuel)
#guard materialize 100000 wide matches .error (.error .outOfFuel)
#guard match materialize 100000 ⟨0, 100000, 1⟩ with
  | .ok (.list es cap) => es.length == 100000 && cap == 100000
  | _ => false

-- The final position of the private cursor is an Int, even if a
-- one-step snapshot crosses from Int.MAX to Int.MIN (D-0032).
private def lastStep : EvalM (Value × Value × Value) := do
  let t := RangeType.mk .zero .int
  let slot ← alloc (.struct t.name [("curr", .int wide.stop), ("end", .int wide.start)])
  let env : Env := [("r", ⟨slot, true, t.ty, false⟩)]
  let x ← rangeStep env "r" true
  let pos ← readRef ⟨slot.loc, [.field "curr"]⟩
  return (x, pos, ← rangeStep env "r" false)

#guard (lastStep.run ⟨#[], #[], 0, Thunk.mk fun _ => []⟩).1 matches
  .ok (.int 9223372036854775807, .int (-9223372036854775808), .bool false)

end MojoGrimoireTest.Interp.Range
