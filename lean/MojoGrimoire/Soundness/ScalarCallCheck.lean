import MojoGrimoire.Soundness.ScalarCall
import MojoGrimoire.Soundness.ScalarElab
import MojoGrimoire.Soundness.ScalarSimple
import MojoGrimoire.Soundness.ScalarCallOperand
import MojoGrimoire.Soundness.ScalarCheckExpr

/-!
Validating a statement that calls a function with scalar arguments, in a
program of the fragment. The statement checks the call as an
expression, then finds that it points into no temporary. Every step reads
the state and changes nothing but the changes it records, and success
types the call.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A call to a function of a program of the fragment points into no temporary. -/
theorem tempOrigin_call {prog : Program} {s : Check.State} {f : Name} {args : List Expr}
    (fragment : ListFunctions prog) (free : structFree prog f = true) :
    CheckReads (tempOrigin prog false (.call f args)) s (· = false) := by
  rw [tempOrigin]
  simp only [findVar, bind_assoc]
  apply CheckReads.bind (CheckReads.get s)
  intro st same
  rw [same]
  split
  · rename_i hsig
    obtain ⟨fd, callee, eq⟩ := fragment.signature free hsig
    simp [funSig, callee.origin] at eq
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

/-- Checking a call statement reads the state, and types the call. -/
theorem checkedScalarCall {prog : Program} {sig : FunDecl} {s : Check.State} {f : Name}
    {args : List Expr} {L : List Name} (mode : ScalarMode s) (fragment : ListFunctions prog)
    (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L s.vars)
    (free : callsFree prog (.call f args) = true) (scalar : scalarExpr (.call f args) = true) (avoid : avoids prog L (.call f args) = true) :
    CheckReads (checkSimple prog sig (.expr (.call f args))) s
      (fun _ => ∃ t, ScalarTypedAs prog (Strict s) s.vars (.call f args) t) := by
  unfold checkSimple
  apply CheckReads.bind (checkSetterReads prog _ s)
  intro _ _
  simp only [checkExpr]
  apply CheckReads.bind (checkedScalarExpr mode fragment noTemps locals free scalar avoid false)
  intro t typed
  apply CheckReads.bind (tempOrigin_call (s := s) fragment (callsFree_call free).1)
  rintro _ rfl
  exact CheckReads.pure s ⟨t, typed⟩

/-- A checked call statement keeps the frame and every variable's state. -/
theorem checkedCallStmt {L : List Name} {prog sig res s s' f args} (mode : ScalarMode s) (locals : ScalarVars L s.vars)
    (fragment : ListFunctions prog) (free : callsFree prog (.call f args) = true) (scalar : scalarExpr (.call f args) = true)
    (avoid : avoids prog L (.call f args) = true)
    (check : (checkSimple prog sig (.expr (.call f args))).run s = .ok ((),s')) :
    CheckedScalarStmt prog L res (.expr (.call f args)) s s' := by
  obtain ⟨same, t, typed⟩ :=
    checkedScalarCall mode fragment locals.noTemps locals.access free scalar avoid s.changes () s' check
  rw [same]
  exact .ofScope locals rfl (fun strict => RunsStmt.call (typed.strict strict))
    (ScalarChanges.unchanged _) rfl rfl rfl

end MojoGrimoire.Soundness
