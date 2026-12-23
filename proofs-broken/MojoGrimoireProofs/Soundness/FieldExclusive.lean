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

/-- A direct borrow of a variable or a field chain has one location,
with exactly the fields of the path in order. -/
theorem locationArgs_fields {prog : Program} {s : Check.State} {prm : Param}
    {v : VarState} {p : Place} {steps : List Step}
    (path : fieldSteps p = some (v.name, steps))
    (found : s.vars.find? (·.name == v.name) = some v) (access : ScalarAccess v.access)
    (mode : prm.conv = .read ∨ prm.conv = .mutable) (borrow : passedByValue prog prm = false) :
    (locationArgs prog [prm] [.place p]).run s =
      .ok ([{ conv := prm.conv, place := p, places := [p],
              shapes := [some (v.name, (splitPlace p).2.map ShapeStep.field)] }], s) := by
  have int := intElemBool_fields prog path
  have direct := resolvePlace_local (p := p) (v := v) (vars := s.vars)
    (by rw [(splitPlace_fields path).1]; exact found) access.notAlias
  have shape : placeShape prog p = pure (some (v.name, (splitPlace p).2.map ShapeStep.field)) := by
    rw [placeShape_eq, (shapeOf_fields prog path).1, pure_bind]
    rfl
  exact locationArgs_direct mode borrow direct (by rw [int]; rfl) (by rw [shape]; rfl)

variable {prog : Program} {s mid checked out : Check.State} {env : Env}
  {params : List Param} {args : List Expr} {locs : List PassedLoc}

/-- Two arguments of a checked call whose run-time references overlap
must both be reads. The other arguments can include copied values. -/
theorem fieldArgumentsApart
    (located : (locationArgs prog params args).run s = .ok (locs, mid))
    (exclusive : (checkExclusive locs).run checked = .ok ((), out)) (frame : CellsApart s.vars env) :
    (args.zip params).Pairwise fun a b => ∀ r t,
      FieldOrigin prog s.vars env a r → FieldOrigin prog s.vars env b t → Overlaps r t →
      a.2.conv = .read ∧ b.2.conv = .read := by
  apply List.pairwise_of_forall_sublist
  intro a b sub r t first second over
  cases first with
  | @direct p prm v base steps path found access lookup mode borrow change =>
    cases second with
    | @direct q other w root more path' found' access' lookup' mode' borrow' change' =>
      rw [fieldSteps_path path, fieldSteps_path path'] at over
      have ⟨roots, relative⟩ := fieldOverlap (u := base) (v := root) over
      by_cases same : v.name = w.name
      · rw [← same] at found'
        cases Option.some.inj (found.symm.trans found')
        have eq : base = root := congrArg Binding.ref (Option.some.inj (lookup.symm.trans lookup'))
        exact directArguments_read located exclusive sub mode mode'
          (locationArgs_fields path found access mode borrow)
          (locationArgs_fields path' found access' mode' borrow') (relative eq)
      · have ro := frame _ (List.mem_of_find?_eq_some found) _ (List.mem_of_find?_eq_some found')
          same _ _ lookup lookup' rfl rfl roots
        exact ⟨mode.resolve_right fun m => canChange_readOnly (change m) ro.1,
          mode'.resolve_right fun m => canChange_readOnly (change' m) ro.2⟩

/-- Translate exclusivity into the premise of parameter binding. A copied
value or temporary contributes no place. Matching by position keeps two
occurrences of the same expression distinct. -/
theorem PlacesApart.ofChecked {actual : List Arg}
    (located : (locationArgs prog params args).run s = .ok (locs, mid))
    (exclusive : (checkExclusive locs).run checked = .ok ((), out)) (frame : CellsApart s.vars env)
    (arity : args.length = params.length)
    (origins : ∀ a p r, ((a, p), .place r) ∈ (args.zip params).zip actual →
      FieldOrigin prog s.vars env (a, p) r) :
    PlacesApart params actual := by
  have apart := fieldArgumentsApart located exclusive frame
  clear located exclusive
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
        | value | temp | tempBack => exact tail
        | place r =>
          refine ⟨?_, tail⟩
          intro q t mem over
          obtain ⟨b, pair, atArg⟩ := argumentAt (by simpa using arity : args.length = params.length) mem
          exact apart.1 _ pair _ _ (origins a p r (.head _)) (origins b q t (.tail _ atArg)) over

end MojoGrimoire.Soundness
