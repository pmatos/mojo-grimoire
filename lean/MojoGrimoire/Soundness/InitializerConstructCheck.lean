import MojoGrimoire.Check.KeepPlain
import MojoGrimoire.Check.KeepReads
import MojoGrimoire.Check.ListMethods
import MojoGrimoire.Soundness.ListIndexCheck
import MojoGrimoire.Soundness.ScalarCallOperand

/-!
Fieldwise construction while an initializer is still filling its receiver.
Every field takes its argument by value. For literal arguments and named
variables, validation preserves the frame without requiring a whole struct
in every binding. In particular, `self` need not be complete yet.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check

/-- A fieldwise initializer checks an integer or Boolean literal by value
and a variable at its place. Only the variable needs a later read. -/
theorem checkedFieldArgument {prog : Program} {s : Check.State} {a : Expr}
    (simple : (∃ i, a = .int i) ∨ (∃ b, a = .bool b) ∨ ∃ x, a = .place (.var x))
    (fit : Fit) (callee x : Name) (ty : Ty) :
    CheckReads (checkArg prog fit callee ⟨.owned, x, ty⟩ .call a) s
      (fun l => l.1 = ScalarCheck.scalarPlaces a) := by
  rcases simple with ⟨i, rfl⟩ | ⟨b, rfl⟩ | ⟨y, rfl⟩
  case inr.inr =>
    rw [Check.checkArg_place, Check.checkIndices_var, pure_bind]
    exact CheckReads.bind (CheckReads.ofReadOnly (Untouched.passPlace_readonly prog fit callee .owned ty (.var y)) s)
      fun _ _ => CheckReads.bind (ScalarCheck.markReads s) fun _ _ => CheckReads.pure _ rfl
  all_goals
    rw [Check.checkArg_operand _ _ _ _ _ (by simp) (by simp) (by simp), Check.passExprArg_eq]
    have byValue := Check.passedByValue_owned prog (prm := ⟨.owned, x, ty⟩) rfl
    have notOut : (Conv.owned == .out) = false := rfl
    have notMut : (Conv.owned == .mutable) = false := rfl
    simp only [byValue, notOut, notMut, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, pure_bind]
    apply CheckReads.bind (ScalarCheck.resultCopyRetry (Q := fun u => u = .int ∨ u = .bool) _ _ _ _ ?_ ?_)
    · intro _ _
      apply CheckReads.bind (ScalarCheck.markReads s)
      intro _ _
      first | rw [Check.lateLocs_int] | rw [Check.lateLocs_bool]
      rw [Check.locsOf_eq, Check.locOf_eq]
      simp only [bind_assoc]
      apply CheckReads.bindGet
      intro _
      first | rw [Check.locOfAs_int] | rw [Check.locOfAs_bool]
      simp only [pure_bind]
      exact CheckReads.pure _ rfl
    · first | rw [Check.checkExprAs_int] | rw [Check.checkExprAs_bool]
      exact CheckReads.pure _ (by simp)
    · rintro _ (rfl | rfl) <;> cases ty <;> rfl

/-- Validation of a fieldwise construction from literals and variables
reads the frame, even when the frame includes a receiver under construction. -/
theorem checkedInitializerConstruct {prog : Program} {s : Check.State} {name : Name} {args : List Expr}
    {sd : StructDecl} (strict : Strict s) (found : findStruct prog name = some sd)
    (noInit : sd.init = none) (fieldwise : sd.fieldwiseInit = true)
    (simple : ∀ a ∈ args, (∃ i, a = .int i) ∨ (∃ b, a = .bool b) ∨ ∃ x, a = .place (.var x)) :
    CheckReads (checkExprAs prog false (.call name args)) s (fun _ => True) := by
  have sig := Check.callSig_fieldwise found noInit fieldwise
  have plain : Untouched.plainArgs args = true := by
    refine (Untouched.plainArgs_iff args).mpr fun a mem => ?_
    rcases simple a mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have notInst : s.phase ≠ .inst := by simp [strict.2]
  let ps := sd.fields.map fun (x, t) => (⟨.owned, x, t⟩ : Param)
  have owned : ∀ p ∈ ps, p.conv = .owned := by
    intro p mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  have check (fit : Fit) := ScalarCheck.checkedArguments (prog := prog) (s := s)
    (fun _ _ => True) fit name .call ps.length args.length ps args
    (fun a mem => Untouched.plainExpr_noDrops ((Untouched.plainArgs_iff args).mp plain a mem))
    (fun a p mem => by
      obtain ⟨ha, hp⟩ := List.of_mem_zip mem
      obtain ⟨⟨x, ty⟩, _, rfl⟩ := List.mem_map.mp hp
      exact (checkedFieldArgument (simple _ ha) fit name x ty).weaken
        fun _ places => ⟨trivial, places, nofun, nofun⟩)
  rw [Check.checkExprAs_call]
  dsimp only
  split
  all_goals
    apply CheckReads.bind (resolveCalleeReads prog name _ s)
    intro _ _
    try (apply CheckReads.bind (typeFirstReads _ _ _ _ s); intro _ _)
    apply CheckReads.bind (requireInPlaceReads _ _ s)
    intro _ _
    apply CheckReads.bind (CheckReads.ofReadOnly (CallInput.reject_called_state _ _ _) s)
    intro _ _
    rw [sig]
    apply CheckReads.bind (CheckReads.ofReadOnly (Untouched.locationArgs_readonly prog ps _) s)
    intro locs _
    apply CheckReads.bindGet
    intro _
    rw [Check.callOrder_eq]
    simp only [bind_assoc]
    apply CheckReads.bind (CheckReads.rejectMisfit _ _ s)
    intro _ _
    apply CheckReads.bind (check _)
    intro marks _
    apply CheckReads.bind (CheckReads.ofReadOnly (CallInput.exclusive_state locs []) s)
    intro _ _
    simp only [pure_bind, Check.finishCall_eq, Bool.false_and, Bool.false_eq_true, ite_false,
      Check.finishGetterLoads_clean prog _ _ (Untouched.plainArgs_clean prog _ plain),
      Untouched.plainArgs_literalDrops prog plain, Untouched.plainArgs_consumed _ plain,
      List.forIn_nil]
    rw [Check.changedArgs_readOwned _ _ _ (fun p mem => .inr (owned p mem))]
    simp only [pure_bind, List.forIn_nil]
    apply CheckReads.bind (CheckReads.ofReadOnly (Untouched.recheckArgs_readonly prog _ marks) s)
    intro _ _
    apply CheckReads.bind (CheckReads.ofReadOnly (Untouched.recheckIntElemArgs_readonly prog ps _ marks) s)
    intro _ _
    apply CheckReads.bind (CheckReads.ofRun (post := fun _ => True) (fun _ => Check.instCall_run prog name notInst) trivial)
    intro _ _
    exact CheckReads.ofReadOnly (Untouched.refResult_readonly _ _ _ _) s

end MojoGrimoire.Soundness
