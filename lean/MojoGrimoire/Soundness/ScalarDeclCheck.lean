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
but for the changes its initializer records,
and its initializer, if present, has a typing derivation at its declared type. -/
theorem checkedScalarDecl {prog : Program} {sig : FunDecl} {s s' : Check.State}
    {x : Name} {t : Ty} {init : Option Expr} {L : List Name}
    (mode : ScalarMode s) (fragment : ListFunctions prog)
    (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L s.vars) (lenFree : L = [] ∨ findCallee prog "len" = none)
    (scalar : t = .int ∨ t = .bool) (expr : ∀ e, init = some e → scalarExpr e = true)
    (avoid : ∀ e, init = some e → avoids L e = true)
    (ok : (checkSimple prog sig (.decl x t init)).run s = .ok ((), s')) :
    (∀ v ∈ s.vars, v.name ≠ x) ∧ (∀ e, init = some e → ScalarTypedAs prog (Strict s) s.vars e t) ∧
    s' = {s with vars := scalarLocal x t init.isSome :: s.vars, changes := s'.changes} := by
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  unfold checkSimple at ok
  dsimp only at ok
  obtain ⟨u, mid, input, rest⟩ := bind_ok ok
  unfold checkDeclInput at input
  with_reducible rw [scalar_visible scalar] at input
  with_reducible rw [pure_bind] at input
  rw [ScalarCheck.bindOk _ get] at input
  cases present : s.vars.any (·.name == x) with
  | true =>
    simp only [present, ite_true] at input
    obtain ⟨a, mid', dup, _⟩ := bind_ok input
    exact False.elim ((CheckReads.typedFirst (s := s) _ (CheckReads.fail (post := fun _ => False) _))
      s.changes a mid' dup).2
  | false =>
    have fresh : ∀ v ∈ s.vars, v.name ≠ x := fun v mem eq =>
      (List.any_eq_false.mp present v mem) (by simp [eq])
    refine ⟨fresh, ?_⟩
    simp only [present, Bool.false_eq_true, ite_false, scalar_declarable prog scalar, ite_true] at input
    cases init with
    | none =>
      cases input
      refine ⟨by simp, ?_⟩
      cases rest
      rfl
    | some e =>
      obtain ⟨state, typed⟩ := checkedScalarInitValue t mode fragment noTemps locals lenFree (expr e rfl) (avoid e rfl)
        s.changes u mid input
      refine ⟨?_, ?_⟩
      · rintro e' ⟨⟩
        exact typed
      · cases rest
        rw [state]
        rfl

end MojoGrimoire.Soundness
