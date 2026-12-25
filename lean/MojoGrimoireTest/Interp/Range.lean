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

private def runEmpty {α : Type} (action : EvalM α) : Except Signal α :=
  (action.run ⟨#[], #[], 0, Thunk.mk fun _ => [], none, [], none, {}, {}⟩).1

private def materialize (fuel : Nat) (r : IntRange) : Except Signal Value :=
  runEmpty (rangeList fuel r)

/-- The elements and the capacity of the list that a run gives. -/
private def listed : Except Signal Value → Option (List Value × Nat)
  | .ok (.list es cap) => some (es.toList, cap)
  | _ => none

#guard IntKind.int.bounds.fits wide.start && IntKind.int.bounds.fits wide.stop
#guard !IntKind.int.bounds.fits (wide.start - 1) && !IntKind.int.bounds.fits (wide.stop + 1)
#guard listed (materialize 0 ⟨0, 5, 0⟩) matches some ([], 0)
#guard listed (materialize 3 ⟨7, 2, -2⟩) matches some ([.int 7, .int 5, .int 3], 3)
#guard materialize 2 ⟨7, 2, -2⟩ matches .error (.error .outOfFuel)
#guard listed (materialize 1 ⟨wide.stop, wide.stop + 1, 1⟩) matches
  some ([.int 9223372036854775807], 1)
#guard listed (materialize 2 ⟨wide.stop, wide.stop + 2, 1⟩) matches
  some ([.int 9223372036854775807, .int (-9223372036854775808)], 2)
#guard listed (materialize 1 ⟨wide.start - 1, wide.start, 1⟩) matches
  some ([.int 9223372036854775807], 1)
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
  let env : Env := [("r", ⟨slot, true, t.ty, false, none⟩)]
  let x ← rangeStep env "r" true
  let pos ← readRef ⟨slot.loc, [.field "curr"]⟩
  return (x, pos, ← rangeStep env "r" false)

#guard runEmpty lastStep matches
  .ok (.int 9223372036854775807, .int (-9223372036854775808), .bool false)

-- Construction normalizes a zero stride before the first read.
#guard rangeValue .strided ⟨5, 1, 0⟩ matches .struct _
  [("start", .int 0), ("end", .int 0), ("step", .int 1), ("idx", .int 0)]

-- A nonzero idx exhausts the cursor before it reads the end or step.
#guard runEmpty (rangeLength ⟨.strided, .int⟩ [("start", .int 3), ("end", .uninit),
    ("step", .uninit), ("idx", .int (-1))]) matches .ok (.int 0)

-- A live step takes the entire stride. A reference sees the wrapped
-- position and idx. The private copy reaches the bound and keeps idx.
private def pairedStep : EvalM (List Value) := do
  let t := RangeType.mk .strided .int
  let live ← alloc (rangeValue t.form ⟨wide.stop - 1, wide.stop, 3⟩)
  let privateSlot ← alloc (← readRef live)
  let env : Env := [("r", ⟨privateSlot, true, t.ty, false, none⟩)]
  let start (r : Ref) : Ref := ⟨r.loc, [.field "start"]⟩
  let idx (r : Ref) : Ref := ⟨r.loc, [.field "idx"]⟩
  let alias := start live
  let first ← advanceRange { structs := [], funs := [] } live
  let available ← rangeStep env "r" false
  let second ← rangeStep env "r" true
  return [first, ← readRef alias, ← readRef (idx live), available, second,
    ← readRef (start privateSlot), ← readRef (idx privateSlot), ← rangeStep env "r" false]

#guard runEmpty pairedStep matches
  .ok [.int 9223372036854775806, .int (-9223372036854775807), .int 1, .bool true,
    .int 9223372036854775806, .int 9223372036854775807, .int 0, .bool false]

end MojoGrimoireTest.Interp.Range
