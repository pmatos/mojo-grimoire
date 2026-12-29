import MojoGrimoire.Elab.Quick.Expression

/-!
The work of finding what dies among the operands (#971, #305), compared
with searching all live slots. The counts measure a single operation.
The allocation tests also exercise the search through elaboration, both
in a call plan and in the ordinary rules.
-/

namespace MojoGrimoireTest.Elab.OperandDeaths

open MojoGrimoire.Core MojoGrimoire.Elab MojoGrimoire.Check

/-- `opDrops` as it is defined, with its work. The operands are gathered as
`OperandDeaths.drops` gathers them, so that only the searches differ. -/
private def scanned (owned : List Place) (direct : List (List Place × Bool)) (after : List Place) :
    Counted (List Place × List Place × List Place) :=
  let refs := OperandDeaths.byRef [] direct
  let vals := OperandDeaths.byVal [] direct
  let late := Counted.outside after refs.value
  let atLoad := Counted.prepend late.value after
  let read := Counted.outside atLoad.value vals.value
  let pre := Counted.filter (Counted.contains owned) read.value
  let used := Counted.filter (Counted.contains refs.value) owned
  let post := Counted.outside after used.value
  let live := Counted.prepend read.value atLoad.value
  let dying := Counted.outside after live.value
  let held := Counted.filter (fun q => Counted.any (fun p => ⟨belowPlace p q, 0⟩) dying.value) owned
  let parts := Counted.outside live.value held.value
  let all := Counted.prepend parts.value live.value
  ⟨(outerOnly pre.value, outerOnly post.value, all.value),
    refs.work + vals.work + late.work + atLoad.work + read.work + pre.work + used.work + post.work + live.work +
      dying.work + held.work + parts.work + all.work⟩

private theorem scanned_value (owned : List Place) (direct : List (List Place × Bool)) (after : List Place) :
    (scanned owned direct after).value = opDrops owned direct after := by
  have both (f g : Place → Bool) (l : List Place) : (l.filter f).filter g = l.filter fun x => f x && g x := by
    rw [List.filter_filter]; exact List.filter_congr fun x _ => Bool.and_comm _ _
  have flip (f g : Place → Bool) (l : List Place) : (l.filter f).filter g = l.filter fun x => g x && f x := by
    rw [List.filter_filter]
  simp only [scanned, opDrops, OperandDeaths.byRef_value, OperandDeaths.byVal_value, Counted.outside_value,
    Counted.prepend_value, Counted.filter_value, Counted.contains_value, Counted.any_value]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact congrArg outerOnly (flip _ _ _)
  · exact congrArg outerOnly (both _ _ _)

private def v (i : Nat) : Place := .var s!"v{i}"
private def slots (n : Nat) : List Place := (List.range n).map v
private def part : Place := .field (v 0) "f"

-- The slot is read again later; it dies once it is read, or once the operation is done; its part dies with it.
#guard (OperandDeaths.drops (slots 3) [([v 1], true)] (slots 3)).value == ([], [], slots 3)
#guard (OperandDeaths.drops (slots 3) [([v 0], true)] [v 1, v 2]).value == ([v 0], [], [v 1, v 2, v 0])
#guard (OperandDeaths.drops (slots 3) [([v 0], false)] [v 1, v 2]).value == ([], [v 0], [v 1, v 2, v 0])
#guard (OperandDeaths.drops [v 0, part] [([v 0, part], false)] []).value == ([], [v 0], [v 0, part])
#guard (OperandDeaths.drops [v 0, part] [([v 0], true)] []).value == ([v 0], [], [v 0, part])
#guard (OperandDeaths.drops [v 1, v 0, v 1] [([v 0, v 1], true), ([v 1], false), ([v 0], true)] []).value ==
  ([v 0], [v 1, v 1], [v 1, v 0])

-- Repeated slots survive within the first operand by reference and the
-- last by value. The post-operation drops follow the owned list instead.
#guard (OperandDeaths.drops [v 1, v 0, v 1]
  [([v 0, v 0], false), ([v 1, v 0, v 1], false)] []).value ==
  ([], [v 1, v 0, v 1], [v 0, v 0, v 1, v 1])
#guard (OperandDeaths.drops [v 1, v 0, v 1]
  [([v 0, v 0, v 1], true), ([v 0, v 0], true)] []).value ==
  ([v 1, v 0, v 0], [], [v 1, v 0, v 0])

-- The comparison below shares byRef. Check independently that empty
-- operands visit only the operand, even after a large first contribution.
#eval do
  for n in [100, 200] do
    let ps := slots n
    let direct := (ps, false) :: List.replicate n ([], false)
    let refs := OperandDeaths.byRef [] direct
    let result := OperandDeaths.drops [] direct []
    unless refs.value == ps && refs.work == 2 * n + 1 &&
        result.value == ([], [], ps) && result.work == 5 * n + 2 do
      throw (IO.userError s!"empty reference operands at {n}: {refs.work}, {result.work}")

/-- The work of one operation among `n` live slots. -/
private abbrev Find := List Place → List (List Place × Bool) → List Place → Counted (List Place × List Place × List Place)
private def reads (find : Find) (n : Nat) : Nat := (find (slots n) [([v 0], true)] (slots n)).work
private def ends (find : Find) (n : Nat) : Nat := (find (slots n) [([v 0], true), ([v 1], false)] ((slots n).drop 2)).work
private def holds (find : Find) (n : Nat) : Nat := (find (part :: slots n) [([v 0], false)] ((slots n).drop 1)).work

private def scaling (name : String) (cost : Find → Nat → Nat) (n : Nat)
    (bound : Nat → Nat → Bool) : IO Unit := do
  let (a, b) := (cost scanned n, cost scanned (2 * n))
  let (c, d) := (cost OperandDeaths.drops n, cost OperandDeaths.drops (2 * n))
  unless a * 3 ≤ b && c > 0 && bound c d && d < b do
    throw (IO.userError s!"{name}: old {a} → {b}, new {c} → {d}")

#eval do
  -- Two visits to the operand, one to its slot and one to the first live slot.
  scaling "nothing dies" reads 200 fun c d => c == 4 && d == 4
  scaling "two slots die" ends 200 fun c d => d ≤ c * 2
  scaling "a part dies with its slot" holds 200 fun c d => d ≤ c * 2

/-- Reading the first live slot again leaves the expression unchanged.
The old search copies the live list when joining it to the operand's
slots. Count allocations here to catch a lost compiler simplification
in a caller, independently of the inspection counts above. -/
private def heartbeats (e : Expr) (live : List Place) : IO Nat := do
  let ctx : Ctx :=
    { prog := { structs := [], funs := [] }, sl := slotsOf [] [] [],
      owned := live, env := [("v0", .int)], params := [] }
  let start ← IO.getNumHeartbeats
  let r := elabExpr ctx false e live
  unless r.out == e && r.uses == [v 0] && r.dropped.isEmpty && r.transferred.isEmpty do
    throw (IO.userError "expected a read of v0 with no drops or transfers")
  let stop ← IO.getNumHeartbeats
  pure (stop - start)

private def firstSlot (name : String) (e : Expr) : IO Unit := do
  let _ ← heartbeats e (slots 8)
  let small ← heartbeats e (slots 8)
  let large ← heartbeats e (slots 512)
  unless small > 0 && large > 0 && large < 2 * small do
    throw (IO.userError s!"{name}: 8 → 512 live slots took {small} → {large} heartbeats")

#eval firstSlot "unary operator" (.unary .neg (.place (v 0)))
#eval firstSlot "copy" (.copy (v 0))

end MojoGrimoireTest.Elab.OperandDeaths
