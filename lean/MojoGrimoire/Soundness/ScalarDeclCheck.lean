import MojoGrimoire.Soundness.ScalarStmtExpr
import MojoGrimoire.Soundness.ScalarScope

/-!
The actual declaration checker checks freshness before adding a binding.
For an accepted scalar initializer, it checks the value at the declared
type and preserves the earlier frame until the new local is introduced.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

namespace ScalarStmtCheck

/-- A successful stateful checker sequence has a successful first action
and continues at its resulting state. -/
theorem bind_ok {α β : Type} {x : CheckM α} {f : α → CheckM β} {s s' val}
    (ok : (x >>= f).run s = .ok (val, s')) :
    ∃ a mid, x.run s = .ok (a, mid) ∧ (f a).run mid = .ok (val, s') := by
  change (x s).bind _ = _ at ok
  cases h : x s with
  | error err => simp [h, Except.bind] at ok
  | ok pair =>
    obtain ⟨a, mid⟩ := pair
    exact ⟨a, mid, h, by simpa [h, Except.bind, StateT.run] using ok⟩

theorem scalar_visible {t : Ty} (scalar : t = .int ∨ t = .bool) : rejectHidden t = pure () := by
  rcases scalar with rfl | rfl <;> rfl

theorem scalar_declarable {t : Ty} (prog : Program) (scalar : t = .int ∨ t = .bool) :
    declarableTy prog t = true := by rcases scalar with rfl | rfl <;> rfl

end ScalarStmtCheck
open ScalarStmtCheck

/-- A successful scalar declaration extends exactly the old checker state,
and its initializer, if present, has a typing derivation at its declared type. -/
theorem checkedScalarDecl {prog : Program} {sig : FunDecl} {s s' : Check.State}
    {x : Name} {t : Ty} {init : Option Expr}
    (phase : s.phase = .flow) (reachable : s.live = true) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : ∀ v ∈ s.vars, v.access = .owned ∧ (v.ty = .int ∨ v.ty = .bool))
    (scalar : t = .int ∨ t = .bool) (expr : ∀ e, init = some e → scalarExpr e = true)
    (ok : (checkSimple prog sig (.decl x t init)).run s = .ok ((), s')) :
    (∀ v ∈ s.vars, v.name ≠ x) ∧ (∀ e, init = some e → ScalarTyped s.vars e t) ∧
    s' = {s with vars := scalarLocal x t init.isSome :: s.vars} := by
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  unfold checkSimple at ok
  dsimp only at ok
  with_reducible rw [scalar_visible scalar] at ok
  with_reducible rw [pure_bind] at ok
  rw [ScalarCheck.bindOk _ get] at ok
  cases present : s.vars.any (·.name == x) with
  | true =>
    simp only [present, ite_true] at ok
    obtain ⟨a, mid, dup, _⟩ := bind_ok ok
    exact False.elim ((CheckReads.typedFirst _ (CheckReads.fail (post := fun _ => False) _)) a mid dup).2
  | false =>
    have fresh : ∀ v ∈ s.vars, v.name ≠ x := fun v mem eq =>
      (List.any_eq_false.mp present v mem) (by simp [eq])
    refine ⟨fresh, ?_⟩
    simp only [present, Bool.false_eq_true, ite_false, scalar_declarable prog scalar, ite_true,
      pure_bind] at ok
    cases init with
    | none =>
      refine ⟨by simp, ?_⟩
      cases ok
      rfl
    | some e =>
      obtain ⟨a, mid, value, rest⟩ := bind_ok ok
      obtain ⟨rfl, typed⟩ := checkedScalarInitValue t phase reachable noTemps locals (expr e rfl) a mid value
      refine ⟨?_, ?_⟩
      · rintro e' ⟨⟩
        exact typed
      · cases rest
        rfl

/-- A scalar runtime frame supplies the ownership and type hypotheses of
the source expression checker. -/
theorem ScalarFrame.ownedScalars {store vars env} (frame : ScalarFrame store vars env) :
    ∀ v ∈ vars, v.access = .owned ∧ (v.ty = .int ∨ v.ty = .bool) := by
  intro v mem
  obtain ⟨_, _, _, _, cell⟩ := frame.lookup mem
  exact ⟨cell.owned, cell.scalar⟩

/-- Checking a source scalar expression and evaluating it yields a scalar
of the checked type whenever the budgets suffice. -/
theorem evalCheckedScalar {prog : Program} {s s' : Check.State} {env m e t} {asRef : Bool}
    (phase : s.phase = .flow) (reachable : s.live = true) (ordinary : s.vars.any (isTempName ·.name) = false)
    (scalar : scalarExpr e = true) (check : (checkExprAs prog asRef e).run s = .ok (t, s'))
    (frame : ScalarFrame m.store s.vars env) : s' = s ∧ ScalarEvaluation prog env m e t := by
  obtain ⟨state, typed⟩ := checkedScalarExpr phase reachable ordinary frame.ownedScalars scalar asRef t s' check
  exact ⟨state, frame.eval prog typed⟩

end MojoGrimoire.Soundness
