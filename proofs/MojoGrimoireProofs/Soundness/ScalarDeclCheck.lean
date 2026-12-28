import MojoGrimoireProofs.Check.DeclCases
import MojoGrimoireProofs.Soundness.ScalarStmtExpr
import MojoGrimoireProofs.Soundness.ScalarScope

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

theorem scalar_visible (prog : Program) {t : Ty} (scalar : t = .int ∨ t = .bool) :
    rejectTypeName prog t = pure () := by
  rcases scalar with rfl | rfl <;> rfl

theorem scalar_declarable {t : Ty} (prog : Program) (scalar : t = .int ∨ t = .bool) (held : Bool) :
    declarableTy prog t held = true := by rcases scalar with rfl | rfl <;> rfl

end ScalarStmtCheck
open ScalarStmtCheck

/-- An expression of the fragment binds no iteration of a loop. -/
theorem initialAccess_scalar {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : opExpr prog P e = true) :
    initialAccess (some e) = .owned := by
  unfold initialAccess
  split
  · next eq => cases eq; exact absurd (opArg_ordinary (opArg_of_expr h)).standard (by decide +kernel)
  · next eq => cases eq; simp [opExpr] at h
  · next eq => cases eq; simp [opExpr] at h
  · next eq => cases eq; simp [opExpr] at h
  · rfl

/-- A successful declaration of a type that may be declared, whose
initializer's check, if any, reads the state, has a fresh name and extends
exactly the old checker state, but for the changes its initializer
records. The initializer satisfies what its check gives. -/
theorem checkedDecl {prog : Program} {sig : FunDecl} {s s' : Check.State} {x : Name} {t : Ty}
    {init : Option Expr} {Q : Expr → Prop} (reached : s.phantom = false) (named : x ≠ "_") (visible : rejectTypeName prog t = pure ())
    (declarable : ∀ held, declarableTy prog t held = true) (noRef : takesReference t = false) (noIter : iteratorArray t = false) (noPointer : holdsPointer t = false)
    (access : ∀ e, init = some e → Q e → initialAccess (some e) = .owned)
    (value : ∀ e, init = some e → CheckReads (checkInitValue prog t e (checkExpr prog e)) s (fun _ => Q e))
    (ok : (checkSimple prog sig (.decl x t init)).run s = .ok ((), s')) :
    (∀ v ∈ s.vars, v.name ≠ x) ∧ (∀ e, init = some e → Q e) ∧
    s' = {s with vars := scalarLocal x t init.isSome :: s.vars, changes := s'.changes} := by
  rw [checkSimple_decl prog sig x t init named] at ok
  obtain ⟨fresh, mid, input, slot⟩ := checkDecl_ok visible declarable noRef noIter noPointer ok
  refine ⟨fresh, ?_⟩
  cases init with
  | none =>
    cases input
    exact ⟨by simp, by rw [slot reached rfl]; rfl⟩
  | some e =>
    obtain ⟨state, given⟩ := value e rfl s.changes () mid input
    refine ⟨by rintro _ ⟨⟩; exact given, ?_⟩
    rw [slot (by rw [state]; exact reached) (access e rfl given), state]
    rfl

/-- A successful scalar declaration extends exactly the old checker state,
but for the changes its initializer records,
and its initializer, if present, has a typing derivation at its declared type. -/
theorem checkedScalarDecl {prog : Program} {sig : FunDecl} {s s' : Check.State}
    {x : Name} {t : Ty} {init : Option Expr} {L R : List Name} {P : List (Name × Ty)}
    (named : x ≠ "_") (mode : ScalarMode s) (fragment : OpFunctions prog)
    (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L R P s.vars)
    (scalar : t = .int ∨ t = .bool) (expr : ∀ e, init = some e → opExpr prog P e = true)
    (avoid : ∀ e, init = some e → opListUses prog L R e = true)
    (ok : (checkSimple prog sig (.decl x t init)).run s = .ok ((), s')) :
    (∀ v ∈ s.vars, v.name ≠ x) ∧ (∀ e, init = some e → ScalarTypedAs prog (Strict s) s.vars e t) ∧
    s' = {s with vars := scalarLocal x t init.isSome :: s.vars, changes := s'.changes} :=
  checkedDecl (errorEdges_quiet mode.quiet).2.2.2 named (scalar_visible prog scalar) (scalar_declarable prog scalar)
    (by rcases scalar with rfl | rfl <;> rfl) (by rcases scalar with rfl | rfl <;> rfl) (by rcases scalar with rfl | rfl <;> rfl) (fun e eq _ => initialAccess_scalar (expr e eq))
    (fun e eq => checkedScalarInitValue t mode fragment noTemps locals (expr e eq) (avoid e eq)) ok

end MojoGrimoire.Soundness
