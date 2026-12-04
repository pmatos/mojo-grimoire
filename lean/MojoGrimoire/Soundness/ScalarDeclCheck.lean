import MojoGrimoire.Soundness.ScalarStmtExpr
import MojoGrimoire.Soundness.ScalarScope
import MojoGrimoire.Check.StmtCases

/-!
The actual declaration checker checks freshness before adding a binding.
For an accepted scalar initializer, it checks the value at the declared
type and preserves the earlier frame until the new local is introduced.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

namespace ScalarStmtCheck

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
  have visible : t.hidden = none := by rcases scalar with rfl | rfl <;> rfl
  obtain ⟨fresh, mid, empty, value, state⟩ := checkSimple_decl_ok visible (scalar_declarable prog scalar) ok
  refine ⟨fresh, ?_⟩
  cases init with
  | none => exact ⟨by simp, by rw [state, empty rfl]; rfl⟩
  | some e =>
    obtain ⟨rfl, typed⟩ :=
      checkedScalarInitValue t phase reachable noTemps locals (expr e rfl) () mid (value e rfl)
    refine ⟨?_, by rw [state]; rfl⟩
    rintro e' ⟨⟩
    exact typed

end MojoGrimoire.Soundness
