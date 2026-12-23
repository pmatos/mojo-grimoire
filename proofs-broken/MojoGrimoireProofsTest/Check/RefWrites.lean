import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Check.RefPassing

/-!
Writes through a reference to an `Int` or a `Bool` variable, and the
reference passed `mut`. The examples feed `resolvePlace_refVar`,
`changePlace_refVar`, `passedPlace_refVar`, `passedPlace_plainVar`,
`locationArgs_mutVar` and `checkExclusive_refVar_origin` the state that
`var x: Int = 1` and `ref r = x` leave, so that their premises are met. The
programs pin what the checker accepts and rejects. Their outputs and
rejections are the reference compiler's (1.3.0.dev2026111905). A program
rejected for a use with no value ends at that use, so that no later use
could be the one rejected.
-/

namespace MojoGrimoireTest.Check.RefWrites

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Check.RefFacts MojoGrimoire.Interp
  MojoGrimoire.Parse TypeCleanup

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

/-- `r` may be `x` only. -/
example : resolvePlace bound.vars (.var "r") = [.var "x"] := resolvePlace_refVar rfl rfl

/-- A change of `r` is recorded on `x`, and invalidates nothing. -/
example (prog : Program) :
    (changePlace prog (.var "r")).run bound = .ok ((), { bound with changes := [("x", [])] }) :=
  changePlace_refVar prog rfl rfl boundOrigins

/-- `r`, passed `mut`, is passed as `x`, whole. -/
example (prog : Program) : (passedPlace prog .mutable (.var "r")).run bound = .ok (rPassed, bound) :=
  passedPlace_refVar prog .mutable rfl rfl

/-- `two(x, r)` passes `x` and `r` `mut`, as the locations `x` and `r`. -/
example (prog : Program) :
    (locationArgs prog [⟨.mutable, "a", .int⟩, ⟨.mutable, "b", .int⟩]
      [.place (.var "x"), .place (.var "r")]).run bound = .ok ([xPassed, rPassed], bound) := by
  rw [locationArgs_mutVar, bind_value (s := bound) (mid := bound) (by
    rw [locationArgs_mutVar, locationArgs_nil]
    simp only [pure_bind]
    rw [bind_value (passedPlace_refVar prog .mutable (s := bound) rfl rfl)]
    rfl)]
  rw [bind_value (passedPlace_plainVar prog .mutable (s := bound) (w := xVar) rfl (by simp [xVar]))]
  rfl

/-- Its exclusivity check rejects them. -/
example (s out : State) : (checkExclusive [xPassed, rPassed]).run s ≠ .ok ((), out) :=
  checkExclusive_refVar_origin (pre := [_]) (post := []) (sub := false) (List.mem_singleton.mpr rfl)

end MojoGrimoireTest.Check.RefWrites
