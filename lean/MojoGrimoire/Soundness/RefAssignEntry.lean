import MojoGrimoire.Check.RefWrites
import MojoGrimoire.Soundness.ScalarAssignCheck

/-!
Where the checker validates ownership, an accepted assignment `r = e`,
with `r` bound with `ref` to a variable `y`, finds `y` initialized in the
state it starts from (`refAssign_entry`). The run reads `y` before it
evaluates `e` (`assignRef_eq`), so this is the fact the run needs.

`checkAssign_refVar` finds `y` initialized in the state that checking `e`
and the construction leave. When both only read the state, the variables
are those on entry, and so is `y`. The hypotheses ask exactly that of the
check of `e`, as `ScalarAssign.assignedRootSource` does for an owned or
`mut` target, so the fact holds for every expression whose check reads
the state. The proof of references to `Int` and `Bool` (`RefFunctions`,
the feature PR of step 2 of #37) supplies that check for the expressions
of its fragment.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck ScalarAssign Check.RefFacts

/-- An accepted `r = e`, with `r` bound with `ref` to `y`, leaves the
variables as they were and, where ownership is validated, finds `y`
initialized on entry, when checking `e` and the construction read the
state and every reference in scope points into whole variables. -/
theorem refAssign_entry {prog : Program} {s out : State} {r y : Name} {v : VarState}
    {m sub tmp : Bool} {e : Expr} {Q : Ty → Prop}
    (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] m sub tmp)
    (whole : VarOrigins s.vars)
    (valueMode : checkExprAs prog false e false (some (.var r)) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (checked : CheckReads (checkExpr prog e) s Q)
    (construction : CheckReads (checkConstructed prog (.var r) e) s (fun _ => True))
    (ok : (checkAssign prog (.var r) e).run s = .ok ((), out))
    (live : s.live = true) (flow : s.phase = .flow) :
    out.vars = s.vars ∧
      ∃ w, s.vars.find? (·.name == y) = some w ∧ initialized w.uninit [] = true := by
  obtain ⟨-, mid, c, value, built, rest⟩ := checkAssign_refVar found access ok
  have target : CheckReads (placeTy prog (.var r)) s (· = v.ty) := by
    intro c' t s' run
    rw [typeOf_var (s := {s with changes := c'}) found] at run
    cases run
    exact ⟨rfl, rfl⟩
  unfold assignValue at value
  simp only [noList, wrong, valueMode, Option.isSome_none, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte] at value
  obtain ⟨midEq, -⟩ := assignmentValueReads target checked s.changes () mid value
  generalize mid.changes = d at midEq
  subst mid
  obtain ⟨builtEq, -⟩ := construction d () c built
  generalize c.changes = d' at builtEq
  subst c
  obtain ⟨outEq, post⟩ := rest found whole
  subst out
  exact ⟨rfl, post live flow |>.2.2⟩

end MojoGrimoire.Soundness
