import MojoGrimoire.Soundness.ScalarCall
import MojoGrimoire.Soundness.ScalarElab
import MojoGrimoire.Soundness.ScalarSimple
import MojoGrimoire.Soundness.ScalarCallOperand
import MojoGrimoire.Soundness.ScalarCheckExpr

/-!
A valid expression statement of the fragment gives its expression a type
and preserves the checker state except for recorded changes. A call also
has its setter and temporary-origin cases checked.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A call to a function of a program of the fragment points into no temporary. -/
theorem tempOrigin_call {prog : Program} {s : Check.State} {f : Name} {args : List Expr}
    (fragment : OpFunctions prog) (free : structFree prog f = true) :
    CheckReads (tempOrigin prog false (.call f args)) s (· = false) := by
  rw [tempOrigin]
  simp only [findVar, bind_assoc]
  apply CheckReads.bind (CheckReads.get s)
  intro st same
  rw [same]
  split
  · rename_i hsig
    obtain ⟨fd, callee, eq⟩ := fragment.signature free hsig
    simp [funSig, callee.origin, Check.resultOut_none callee.noOut] at eq
  · simp only [pure_bind]
    split <;> exact CheckReads.pure s rfl

/-- Checking a call statement as the setter of a subscript, which
inference makes of an assignment to one, restores the state. -/
theorem checkSetterReads (prog : Program) (e : Expr) (s : Check.State) :
    CheckReads (checkSetter prog e) s (fun _ => True) := by
  unfold checkSetter
  repeat' first
    | exact CheckReads.pure _ trivial
    | (apply CheckReads.bindGet; intro _; exact setBack _ _ _)
    | split

/-- Checking an expression statement reads the state and types the expression. -/
theorem checkedScalarExprStmt {prog : Program} {sig : FunDecl} {s : Check.State} {e : Expr}
    {L : List Name} {P : List (Name × Ty)} (mode : ScalarMode s) (fragment : OpFunctions prog)
    (noTemps : s.vars.any (isTempName ·.name) = false) (locals : LocalVars L P s.vars)
    (h : opExpr prog P e = true) (avoid : opListUses prog L e = true) :
    CheckReads (checkSimple prog sig (.expr e)) s
      (fun _ => ∃ t, ScalarTypedAs prog (Strict s) s.vars e t) := by
  have typed := checkedScalarExpr mode fragment noTemps locals h avoid false
  by_cases call : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := call
    rw [Check.checkSimple_expr]
    apply CheckReads.bind (checkSetterReads prog _ s)
    intro _ _
    apply CheckReads.bind typed
    intro t hty
    apply CheckReads.bind (tempOrigin_call (s := s) fragment (opExpr_free h))
    rintro _ rfl
    exact CheckReads.pure s ⟨t, hty⟩
  cases e <;> first
    | exact (call ⟨_, _, rfl⟩).elim
    | (rw [Check.checkSimple_plainExpr _ _ _ rfl]
       exact CheckReads.bind typed fun t hty => CheckReads.pure s ⟨t, hty⟩)
    | simp [opExpr] at h

/-- A checked expression statement keeps the frame and every variable's state. -/
theorem checkedExprStmt {L : List Name} {P : List (Name × Ty)} {prog sig res s s' e} (mode : ScalarMode s)
    (locals : ScalarVars L P s.vars) (fragment : OpFunctions prog) (h : opExpr prog P e = true)
    (avoid : opListUses prog L e = true) (check : (checkSimple prog sig (.expr e)).run s = .ok ((),s')) :
    CheckedScalarStmt prog L P res (.expr e) s s' := by
  obtain ⟨same, _, typed⟩ :=
    checkedScalarExprStmt mode fragment locals.noTemps locals.access h avoid s.changes () s' check
  rw [same]
  exact .ofScope locals rfl (fun strict => RunsStmt.expr (typed.strict strict) h)
    (ScalarChanges.unchanged _) rfl rfl rfl

end MojoGrimoire.Soundness
