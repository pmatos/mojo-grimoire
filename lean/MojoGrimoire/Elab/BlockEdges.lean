import MojoGrimoire.Elab.BlockSteps

/-!
The drops on each edge out of a test. Select only the dying occurrences
before partitioning them by last read. A test that reads a reference
result still holds its origins until the choice of edge.
-/

namespace MojoGrimoire.Elab.BlockPlan

open MojoGrimoire.Core MojoGrimoire.Check LiveLayers

variable {i : OwnedIndex} {ctx : Ctx}

/-- Those last read by the test precede the rest. -/
def edge (i : OwnedIndex) (read live dead : List Place) : Counted (List Stmt) :=
  let slots := i.select dead
  let last (p : Place) :=
    let used := Counted.contains read p
    let stays := Counted.contains live p
    Counted.mk (used.value && !stays.value) (used.work + stays.work)
  let early := Counted.filter last slots.value
  let late := Counted.filter (fun p =>
    let hit := last p
    ⟨!hit.value, hit.work⟩) slots.value
  let order := Counted.prepend late.value early.value
  let out := OwnedIndex.emit order.value (fun _ => true)
  ⟨out.value, slots.work + early.work + late.work + order.work + out.work⟩

theorem edge_eq (hi : i.Correct ctx.owned) (c : Expr) (live dead : List Place) :
    (edge i (uses ctx.sl c) live dead).value = drops (testOrder ctx c live) dead (fun _ => true) := by
  have swap (f g : Place → Bool) : (ctx.owned.filter f).filter g = (ctx.owned.filter g).filter f := by
    simp only [List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm _ _
  simp only [edge, hi.select, Counted.filter_value, Counted.contains_value, Counted.prepend_value,
    OwnedIndex.emit, OwnedIndex.outer_value, OwnedIndex.statements_value, drops, testOrder, List.filter_append]
  rw [swap dead.contains, swap dead.contains]

def test (ctx : Ctx) (i : OwnedIndex) (top : Bool) (c : Expr) (ps : List Place) :
    Counted (Elaborated Expr) :=
  let l := start ps
  let v := value ctx i (input l.value) top c
  ⟨v.value, l.work + v.work⟩

theorem test_eq (hi : i.Correct ctx.owned) (top : Bool) (c : Expr) (ps : List Place) :
    (test ctx i top c ps).value = elabExpr ctx top c ps :=
  value_eq hi (input_correct (start_correct ps)) top c

/-- Complete a loop after walking its body with the test's own exits. -/
def loop (ctx : Ctx) (i : OwnedIndex) (c : Expr) (entry after : List Place)
    (body : List Place × List Stmt) : Counted (List Place × List Stmt) :=
  let sl := ctx.sl
  let head := diff entry (tempsIn c)
  let origins := locSlots ctx.prog sl ctx.env c
  let v := test ctx i false c (union origins (edgesLive sl body.1 after))
  let gone := v.value.dropped ++ consumedIn ctx c
  let held := union origins (diff (tempsIn c) (diff (tempsIn c) body.1))
  let avail := (diff (diff (union head held) (moves sl c)) gone).filter (!underAny gone ·)
  let live := union body.1 after
  let read := uses sl c
  let enter := edge i read live (diff avail body.1)
  let leave := edge i read live (diff avail after)
  ⟨(entry, .whileLoop v.value.out (enter.value ++ body.2) :: leave.value),
    v.work + enter.work + leave.work⟩

theorem loop_eq (hi : i.Correct ctx.owned) (c : Expr) (entry after : List Place)
    (body : Ctx → List Place → List Place × List Stmt) :
    (loop ctx i c entry after (body {ctx with sl := ctx.sl.atLoop after (diff entry (tempsIn c))}
      (diff entry (tempsIn c)))).value = elabLoopWith ctx c entry after body := by
  simp only [loop, elabLoopWith, test_eq hi, edge_eq hi]

/-- An ordinary branch has exactly one continuation for each arm.
Protected bodies and cleanups keep the full rule for their several ways out. -/
def branch (ctx : Ctx) (i : OwnedIndex) (c : Expr) (yes no : List Place × List Stmt) :
    Counted (List Place × List Stmt) :=
  let sl := ctx.sl
  let arms := runArms (armsRun c) yes.1 no.1
  let branches := union arms.1 arms.2
  let edges := edgesLive (sl.armParts c) arms.1 arms.2
  let v := test ctx i true c edges
  let avail := diff (diff (union v.value.uses edges) (moves sl c))
    (v.value.dropped ++ consumedIn ctx c)
  let read := uses sl c
  let live := union read branches
  let left := edge i read branches (diff avail yes.1)
  let right := edge i read branches (if c == casesHead then [] else diff avail no.1)
  ⟨(union live (heldBy (sl.armParts c) (union (diff live arms.1) (diff live arms.2)) []),
    [.ifElse v.value.out (left.value ++ yes.2) (right.value ++ no.2)]),
    v.work + left.work + right.work⟩

theorem branch_eq (hi : i.Correct ctx.owned) (c : Expr) (ways : List Way) (after : List Place)
    (yesLive : Exits → List Place → List Place) (noLive : List Place → List Place)
    (yes : Exits → List Place → List Place × List Stmt) (no : List Place → List Place × List Stmt)
    (hf : (c == .call "$finally" [] || c == .call "$leaving" []) = false)
    (hg : guardedHead c = false) :
    (branch ctx i c (yes (ctx.sl.armExits c noLive after) (blockEnd c (no after).1 after))
      (no after)).value = elabIfWith ctx c (armsRun c) ways after yesLive noLive yes no := by
  simp only [branch, elabIfWith, firstArm, hf, hg, Bool.false_eq_true, ite_false, test_eq hi, edge_eq hi]

end MojoGrimoire.Elab.BlockPlan
