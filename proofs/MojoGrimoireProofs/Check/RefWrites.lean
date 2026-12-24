import MojoGrimoireProofs.Check.RefFacts
import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Check.StmtCases

/-!
What the checker requires and records when a variable `r` bound with `ref`
to a variable `y` is changed by an assignment `r = e`. `r` may be `y` only
(`resolvePlace_refVar`). The assignment is accepted only when the
reference may be changed through (`requireMutable_alias`). It records the
change on `y`, as a whole (`changePlace_refVar`), and then reads `r`, so
that, where the checker validates ownership, `r` is still valid and `y` is
initialized (`checkAssign_refVar`). When every reference in scope points
into whole variables (`VarOrigins`), as a reference to an `Int` or a `Bool`
variable does, the change invalidates no reference.

`y` is found initialized in the state that checking `e` leaves. The run
reads `y` before it evaluates `e` (`MojoGrimoire.Soundness.assignRef_eq`),
so `y` holds a value on entry wherever checking `e` leaves the variables as
they were. `MojoGrimoire.Soundness.refAssign_entry` proves it under its
premises.

The proof of references to `Int` and `Bool` (`RefFunctions`, the feature
PR of step 2 of #37) is to use these facts. They admit no new program.
-/

namespace MojoGrimoire.Check.RefFacts

open MojoGrimoire.Core TypeCleanup CallInput RootCleanup

/-- The variables bound with `ref` among `vars` point into whole
variables: each of their origins is a variable. -/
def VarOrigins (vars : List VarState) : Prop :=
  ∀ v ∈ vars, ∀ os ss m tmp, v.access = .alias os ss m tmp → ∀ o ∈ os, ∃ z, o = .var z

/-- A variable bound with `ref` to the variable `y` may be `y` only. -/
theorem resolvePlace_refVar {vars : List VarState} {r y : Name} {v : VarState} {ss : List Shape} {m tmp : Bool}
    (found : vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] ss m tmp) :
    resolvePlace vars (.var r) = [.var y] :=
  resolvePlace_alias (p := .var r) found access

/-- A loop whose every step yields the value it is given gives that value. -/
theorem forIn_keep {α β : Type} (xs : List α) (f : α → β → CheckM (ForInStep β))
    (skip : ∀ x ∈ xs, ∀ b, f x b = pure (.yield b)) (b : β) : forIn xs b f = pure b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, skip x (by simp), pure_bind]
    exact ih (fun y hy => skip y (by simp [hy])) b

/-- Requiring that a variable bound with `ref` may be changed succeeds,
changing nothing, exactly when the reference may be changed through. -/
theorem requireMutable_alias {s : State} {r : Name} {v : VarState} {os : List Place} {ss : List Shape} {m tmp : Bool}
    (fit : Fit) (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias os ss m tmp) :
    (requireMutable (.var r) fit).run s =
      if m then .ok ((), s) else .error (fit.misfit (CheckError.immutablePlace (.var r))) := by
  unfold requireMutable
  simp only [splitPlace]
  rw [bind_value (lookup_visible r s v found)]
  cases m <;> simp [access, Access.canChange, throughTransfer] <;> rfl

/-- The check of the value `e` of an assignment to the variable `x`, once
the target is checked: against the type of `x`. -/
def assignValue (prog : Program) (x : Name) (e : Expr) : CheckM Unit :=
  if listUnknown e || (wrongIntLiteral e).isSome then do
    checkInitValue prog (← placeTy prog (.var x)) e (checkExprAs prog false e false (some (.var x)))
  else typedFirst (valueOwn prog e) <| copyLast do
    let t ← tryCatch (checkExprAs prog false e false (some (.var x))) fun err => do
      if err matches .implicitCopy _ && e matches .call .. | .method .. then
        expect (← placeTy prog (.var x)) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
      throw err
    expect (← placeTy prog (.var x)) t

end MojoGrimoire.Check.RefFacts
