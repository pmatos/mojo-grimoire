import MojoGrimoire.Soundness.RefAssignEntry

/-!
`refAssign_entry` applies to the state that `var x: Int = 1` and
`ref r = x` leave, and the assignment `r = 2`. Its premises other than
acceptance hold as theorems, and a `#guard` tests that the assignment is
accepted.
-/

namespace MojoGrimoireTest.Soundness.RefAssignEntry

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Check.RefFacts MojoGrimoire.Soundness

/-- The program with no declarations. -/
private def prog : Program := { structs := [], funs := [] }

/-- The variable `x`, an owned `Int` that holds a value. -/
private def xVar : VarState := ⟨"x", .int, .owned, [], [], [[]], [], []⟩

/-- The variable `r`, bound with `ref` to `x`, which may be changed through. -/
private def rVar : VarState := ⟨"r", .int, .alias [.var "x"] true false false, [], [], [], [], []⟩

/-- The state after `var x: Int = 1` and `ref r = x`. -/
private def bound : State := { vars := [rVar, xVar], live := true, stale := [], changes := [], resolved := [] }

private theorem boundOrigins : VarOrigins bound.vars := by
  intro v mem os m sub tmp access o inOs
  simp only [bound, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp only [rVar, Access.alias.injEq] at access
    obtain ⟨rfl, -⟩ := access
    simp only [List.mem_singleton] at inOs
    exact ⟨"x", inOs⟩
  · simp [xVar] at access

-- `r = 2` is accepted, and records a change of `x` only.
#guard match (checkAssign prog (.var "r") (.int 2)).run bound with
  | .ok ((), out) => out.vars == bound.vars && out.changes == [("x", [])]
  | .error _ => false

/-- Checking `2` reads the state and gives `Int`. -/
theorem twoReads : CheckReads (checkExpr prog (.int 2)) bound (· = .int) := by
  unfold checkExpr
  rw [checkExprAs_int]
  exact CheckReads.pure _ rfl

/-- Nothing is built in place of `r`. -/
theorem nothingBuilt :
    CheckReads (checkConstructed prog (.var "r") (.int 2)) bound (fun _ => True) := by
  intro c a s' run
  cases run
  exact ⟨rfl, trivial⟩

/-- So the accepted `r = 2` records changes only, and `x` holds a value on
entry to it. -/
theorem entry {out : State}
    (accepted : (checkAssign prog (.var "r") (.int 2)).run bound = .ok ((), out)) :
    out = {bound with changes := out.changes} ∧
      ∃ w, bound.vars.find? (·.name == "x") = some w ∧ initialized w.uninit [] = true := by
  obtain ⟨same, -, post⟩ := refAssign_entry (r := "r") (v := rVar) (Q := (· = .int)) rfl rfl
    boundOrigins (by rw [checkExpr, checkExprAs_int, checkExprAs_int]) rfl rfl twoReads
    (fun _ h => by subst h; exact fnConverts_of_notFn (fun _ _ _ e => by cases e) _)
    (fun _ => nothingBuilt) accepted
  exact ⟨same, post (by rw [same]; rfl) (by rw [same]; rfl)⟩

end MojoGrimoireTest.Soundness.RefAssignEntry
