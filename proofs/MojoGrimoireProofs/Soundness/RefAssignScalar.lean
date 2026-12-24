import MojoGrimoireProofs.Soundness.RefAssignEntry
import MojoGrimoireProofs.Soundness.ScalarCheckState

/-!
The premises of `refAssign_entry` hold for the scalar expressions of the
shared grammar, in a frame of the fragment, references in scope included.
Such an expression may read through a reference, as the right-hand sides
of `r = r + 1` and `r = set(x) + r` do: checking such an expression and its
construction only reads the state, the frame's references point into
whole variables, and the expression is checked as a value and is neither
a list literal of an unknown element type nor a bracket literal of type
`Int` whose length is not one.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Check.RefFacts ScalarCheck ScalarAssign

/-- An accepted `r = e`, with `r` bound to the variable `y` and `e` a
scalar expression of the grammar, in a frame of the fragment, records
changes only, types `e` at the declared type of `r`, and, where ownership
is validated, finds `y` initialized in the state it starts from. -/
theorem refAssign_scalar {L R : List Name} {P : List (Name × Ty)} {prog : Program} {s out : Check.State}
    {r y : Name} {v : VarState} {ss : List Shape} {m tmp : Bool} {e : Expr} (mode : ScalarMode s)
    (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars)
    (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] ss m tmp)
    (h : opExpr prog P e = true) (avoid : opListUses prog L R e = true)
    (ok : (checkAssign prog (.var r) e).run s = .ok ((), out)) :
    out = {s with changes := out.changes} ∧ ScalarTypedAs prog (Strict s) s.vars e v.ty ∧
      (out.live = true → out.phase = .flow →
        ∃ w, s.vars.find? (·.name == y) = some w ∧ initialized w.uninit [] = true) := by
  have noList : listUnknown e = false := by
    cases e <;> first | rfl | simp [opExpr] at h
  have wrong : wrongIntLiteral e = none := by cases e <;> first | rfl | simp [opExpr] at h
  obtain ⟨noView, noIter⟩ := plainTarget locals.access (List.mem_of_find?_eq_some found)
  exact refAssign_entry found access locals.access.varOrigins noView noIter
    (scalarExprModes (opArg_of_expr h) false false (some (.var r)) false) noList wrong
    (fun _ => typed_fixed)
    (checkedScalarExpr (s := booked s _) ⟨mode.phase, mode.quiet⟩ fragment locals.noTemps locals.access h avoid false) ok

end MojoGrimoire.Soundness
