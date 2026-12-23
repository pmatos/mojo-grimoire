import MojoGrimoireProofs.Check.ElaborationCallChanges

/-!
Deferred rechecks of directly named arguments recover the same whole
values at their saved change marks. Ordinary names introduce no deferred
getter cleanups. The final native call accepts only with its storage intact.
-/

namespace MojoGrimoire.Check.CallInput

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow CallLive

/-- Named arguments are places, so a call over them transfers none. -/
theorem consumedArgs_places (ps : List Param) (xs : List Name) :
    consumedArgs ps (places xs) = [] := by
  induction xs generalizing ps with
  | nil => cases ps <;> rfl
  | cons x xs ih =>
    cases ps with
    | nil => rfl
    | cons prm prms =>
      have h := ih prms
      simp only [places, List.map_cons] at h ⊢
      simp only [consumedArgs]
      rw [h]
      cases prm.conv <;> rfl

theorem plain_literals (p : Program) (xs : List Name) (ks : List Nat) :
    recheckLiterals p (places xs) ks = pure () := by
  induction xs generalizing ks with
  | nil => simp [places,recheckLiterals]
  | cons x xs ih =>
    cases ks with
    | nil => simp [places,recheckLiterals]
    | cons k ks =>
      simp only [places,List.map_cons,recheckLiterals,literalLocs,pure_bind,List.forIn_nil]
      exact ih ks

theorem no_cleanup (p : Program) (xs : List Name) : gettersHaveCleanup p (places xs) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [places,gettersHaveCleanup,getterHasCleanup] at ih ⊢; exact ih

/-- Arguments that are places defer no drops. -/
theorem forM_checkArgLiteralDrops_places (p : Program) (xs : List Name) :
    (places xs).forM (checkArgLiteralDrops p) = pure () := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [places, List.forM_cons, checkArgLiteralDrops] using ih

theorem whole_storage (x : Name) (s out : State) (same : storage out = storage s) (ready : wholeBinding x s) : wholeBinding x out := by
  obtain ⟨v,seen,ordinary,u,m,p⟩ := ready
  refine ⟨v,?_,ordinary,u,m,p⟩
  have eq := congrArg Prod.fst same
  change out.vars = s.vars at eq
  simpa [visible,eq] using seen

end MojoGrimoire.Check.CallInput
