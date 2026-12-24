import MojoGrimoireProofs.Check.FieldPassing
import MojoGrimoireProofs.Soundness.StructArgCheck
import MojoGrimoireProofs.Soundness.StructEval
import MojoGrimoireProofs.Soundness.ScalarBind

/-!
Field arguments in one call. The checker compares paths relative to
the variables in scope. The callee sees paths in store cells, which
may already have a prefix when the caller forwards a borrowed part.
For different caller variables the frame and write permissions matter.
For the same variable the common prefix cancels.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {s mid checked out : Check.State} {env : Env}
  {params : List Param} {args : List Expr} {locs : List PassedLoc}

/-- Two arguments of a checked call whose run-time references overlap
must both be reads. The other arguments can include copied values. -/
theorem fieldArgumentsApart (plain : ∀ p ∈ params, holdsPointer p.ty = false)
    (located : (locationArgs prog params args).run s = .ok (locs, mid))
    (exclusive : (checkExclusive locs).run checked = .ok ((), out)) (frame : CellsApart s.vars env) :
    (args.zip params).Pairwise fun a b => ∀ r t,
      FieldOrigin prog s.vars env a r → FieldOrigin prog s.vars env b t → Overlaps r t →
      a.2.conv = .read ∧ b.2.conv = .read := by
  apply List.pairwise_of_forall_sublist
  intro a b sub r t first second over
  cases first with
  | @direct p prm v base steps path whole found access lookup _ mode borrow view noPtr change =>
    cases second with
    | @direct q other w root more path' _ found' access' lookup' _ mode' borrow' view' noPtr' change' =>
      rw [fieldSteps_path path, fieldSteps_path path'] at over
      have ⟨roots, relative⟩ := fieldOverlap (u := base) (v := root) over
      by_cases same : v.name = w.name
      · rw [← same] at found'
        cases Option.some.inj (found.symm.trans found')
        have eq : base = root := congrArg Binding.ref (Option.some.inj (lookup.symm.trans lookup'))
        exact directArguments_read plain located exclusive sub mode mode'
          (locationArgs_fields path found access borrow view noPtr)
          (locationArgs_fields path' found access' borrow' view' noPtr') whole (relative eq)
      · have ro := frame _ (List.mem_of_find?_eq_some found) _ (List.mem_of_find?_eq_some found')
          same _ _ lookup lookup' rfl rfl roots
        exact ⟨mode.resolve_right fun m => canChange_readOnly (change m) ro.1,
          mode'.resolve_right fun m => canChange_readOnly (change' m) ro.2⟩

/-- Translate exclusivity into the premise of parameter binding. A copied
value or temporary contributes no place. Matching by position keeps two
occurrences of the same expression distinct. -/
theorem PlacesApart.ofChecked {actual : List Arg} (plain : ∀ p ∈ params, holdsPointer p.ty = false)
    (located : (locationArgs prog params args).run s = .ok (locs, mid))
    (exclusive : (checkExclusive locs).run checked = .ok ((), out)) (frame : CellsApart s.vars env)
    (arity : args.length = params.length)
    (origins : ∀ a p r, ((a, p), .place r) ∈ (args.zip params).zip actual →
      FieldOrigin prog s.vars env (a, p) r) :
    PlacesApart params actual := by
  have apart := fieldArgumentsApart plain located exclusive frame
  clear plain located exclusive
  induction params generalizing args actual with
  | nil => cases actual <;> trivial
  | cons p params ih =>
    cases args with
    | nil => simp at arity
    | cons a args =>
      cases actual with
      | nil => trivial
      | cons x actual =>
        rw [List.zip_cons_cons, List.pairwise_cons] at apart
        have tail := ih (args := args) (actual := actual) (by simpa using arity)
          (fun b q t h => origins b q t (.tail _ h)) apart.2
        cases x with
        | value | temp | tempWith => exact tail
        | place r =>
          refine ⟨?_, tail⟩
          intro q t mem over
          obtain ⟨b, pair, atArg⟩ := argumentAt (by simpa using arity : args.length = params.length) mem
          exact apart.1 _ pair _ _ (origins a p r (.head _)) (origins b q t (.tail _ atArg)) over

end MojoGrimoire.Soundness
