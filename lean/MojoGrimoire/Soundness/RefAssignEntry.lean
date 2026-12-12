import MojoGrimoire.Check.RefWrites
import MojoGrimoire.Soundness.ScalarAssignCheck

/-!
An assignment `r = e`, with `r` bound with `ref` to a variable `y`, reads
`y` before it evaluates `e` (`assignRef_eq`), so `y` must hold a value on
entry. `checkAssign_refVar` finds `y` initialized only in the state that
checking `e` and the construction leave. `refAssign_entry` carries that
back to entry when both checks only read the state, and every reference in
scope points into a whole variable (`VarOrigins`). Every frame of the
shared grammar has `VarOrigins` (`LocalVars.varOrigins`), and
`refAssign_scalar` discharges the reads for a right-hand side of the
shared grammar, which may read through references.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck ScalarAssign Check.RefFacts

/-- An accepted `r = e`, with `r` bound with `ref` to `y`, where `e` is
checked as a value and is neither a list literal of an unknown element type
nor a wrong `Int` literal: when checking `e` and the construction only read
the state and every reference in scope points into a whole variable, the
assignment records changes only, `e` has the declared type of `r` in the
sense of `Q`, and, where ownership is validated, `y` is initialized on
entry. -/
theorem refAssign_entry {prog : Program} {s out : State} {r y : Name} {v : VarState}
    {m sub tmp : Bool} {e : Expr} {Q : Ty → Prop}
    (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] m sub tmp)
    (whole : VarOrigins s.vars)
    (valueMode : checkExprAs prog false e false (some (.var r)) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (checked : CheckReads (checkExpr prog e) s Q) (notFn : ∀ t, Q t → fnConverts t v.ty = false)
    (construction : Q v.ty → CheckReads (checkConstructed prog (.var r) e) s (fun _ => True))
    (ok : (checkAssign prog (.var r) e).run s = .ok ((), out)) :
    out = {s with changes := out.changes} ∧ Q v.ty ∧
      (out.live = true → out.phase = .flow →
        ∃ w, s.vars.find? (·.name == y) = some w ∧ initialized w.uninit [] = true) := by
  obtain ⟨-, mid, c, value, built, rest⟩ := checkAssign_refVar found access ok
  have target : CheckReads (placeTy prog (.var r)) s (· = v.ty) :=
    CheckReads.ofRun (fun c => typeOf_var (s := {s with changes := c}) found) rfl
  unfold assignValue at value
  simp only [noList, wrong, valueMode, Option.isSome_none, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte] at value
  obtain ⟨midEq, typed⟩ := assignmentValueReads target checked notFn s.changes () mid value
  generalize mid.changes = d at midEq
  subst mid
  obtain ⟨builtEq, -⟩ := construction typed d () c built
  generalize c.changes = d' at builtEq
  subst c
  obtain ⟨outEq, post⟩ := rest found whole
  subst out
  exact ⟨rfl, typed, fun live flow => (post live flow).2.2⟩

end MojoGrimoire.Soundness
