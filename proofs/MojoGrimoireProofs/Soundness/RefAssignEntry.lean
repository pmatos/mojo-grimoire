import MojoGrimoireProofs.Check.RefWrites
import MojoGrimoireProofs.Soundness.ScalarAssignCheck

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
nor a wrong `Int` literal: when checking `e` only reads
the state and every reference in scope points into a whole variable, the
assignment records changes only, `e` has the declared type of `r` in the
sense of `Q`, and, where ownership is validated, `y` is initialized on
entry. -/
theorem refAssign_entry {prog : Program} {s out : State} {r y : Name} {v : VarState}
    {ss : List Shape} {m tmp : Bool} {e : Expr} {Q : Ty → Prop}
    (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] ss m tmp)
    (whole : VarOrigins s.vars) (noView : isView v.ty = false) (noIter : isIterator v.ty = false)
    (valueMode : checkExprAs prog false e false (some (.var r)) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (fixed : ∀ t, Q t → fixedTy t = true)
    (checked : CheckReads (checkExpr prog e) (booked s ⟨s.slotted, s.slotFrom, standingLiteral e, s.owed⟩) Q)
    (ok : (checkAssign prog (.var r) e).run s = .ok ((), out)) :
    out = {s with changes := out.changes} ∧ Q v.ty ∧
      (out.live = true → out.phase = .flow →
        ∃ w, s.vars.find? (·.name == y) = some w ∧ initialized w.uninit [] = true) := by
  obtain ⟨-, mid, c, value, built, rest⟩ := checkAssign_refVar found access noView noIter ok
  have target : CheckReads (placeTy prog (.var r)) (booked s ⟨s.slotted, s.slotFrom, standingLiteral e, s.owed⟩)
      (· = v.ty) :=
    CheckReads.ofRun (fun c => typeOf_var (s := {s with changes := c, standing := standingLiteral e}) found) rfl
  unfold assignValue at value
  simp only [noList, wrong, valueMode, Option.isSome_none, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte] at value
  rw [bindOk _ (typeOf_var found)] at value
  obtain ⟨⟨⟩, conv, converted, value⟩ := Check.CallInput.bind_success value
  obtain ⟨convEq, -⟩ := convertLiteral_reads prog v.ty e s s.changes _ _ converted
  generalize conv.changes = b at convEq
  subst conv
  obtain ⟨midEq, typed⟩ := standingReads (assignmentValueReads fixed
    (whole.plain v (List.mem_of_find?_eq_some found)) target checked) b () mid value
  generalize mid.changes = d at midEq
  subst mid
  obtain ⟨builtEq, -⟩ := constructedReads prog (.var r) e s d () c built
  generalize c.changes = d' at builtEq
  subst c
  obtain ⟨outEq, post⟩ := rest found whole
  subst out
  exact ⟨rfl, typed, fun live flow => (post live flow).2⟩

end MojoGrimoire.Soundness
