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

/-- A named argument is no element of an `Int`, so the call's own changes
recheck nothing on that count. -/
theorem recheckIntElemArgs_places (p : Program) :
    ∀ (params : List Param) (xs : List Name) (k : Nat),
      recheckIntElemArgs p params (places xs) (marks xs k) = pure () := by
  intro params
  induction params with
  | nil => intro xs k; cases xs <;> rfl
  | cons prm prms ih =>
    intro xs k
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases c : prm.conv <;>
        simpa [places, marks, recheckIntElemArgs, c, intElemBool_var p x] using ih xs k

theorem named_rechecks (p : Program) (xs : List Name) (s : State)
    (ready : ∀ x ∈ xs, wholeBinding x s) : (recheckLocs p (marks xs s.changes.length)).run s = .ok ((),s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t,read⟩ := read_whole p s x (ready x List.mem_cons_self)
    have unchanged : (requireUnchanged p (.var x) s.changes.length).run s = .ok ((),s) := by
      simp [requireUnchanged]; rfl
    have tail := ih (fun y h => ready y (List.mem_cons_of_mem _ h))
    simp only [marks,List.map_cons,recheckLocs,List.forM_eq_forM,List.forM_cons,List.forM_nil,bind_assoc,pure_bind] at tail ⊢
    rw [StateT.run_bind,read]
    change (do requireUnchanged p (.var x) s.changes.length; _).run s = _
    rw [StateT.run_bind,unchanged]
    exact tail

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

theorem finish_storage (p : Program) (sig : Signature) (xs : List Name) (f : Name) (s out : State) (asRef : Bool) (res : Ty)
    (ready : ∀ x ∈ xs, wholeBinding x s)
    (ok : (finishCall p asRef false f sig (places xs) (marks xs s.changes.length)).run s = .ok (res,out)) :
    storage out = storage s := by
  have operands : (recheckArgs p (places xs) (marks xs s.changes.length)).run s = .ok ((),s) := by
    unfold recheckArgs
    rw [StateT.run_bind,named_rechecks p xs s ready,plain_literals]
    rfl
  have load : finishGetterLoads p (places xs) (callLoadOrder p f sig.params) .noneType = pure .noneType := by
    simp [finishGetterLoads,no_cleanup]
  have drops := forM_checkArgLiteralDrops_places p xs
  simp only [finishCall, consumedArgs_places, recheckIntElemArgs_places, Bool.false_and,
    Bool.false_eq_true, ite_false, load, drops, pure_bind] at ok
  rw [StateT.run_bind,operands] at ok
  change (do
    let changed ← changedArgs p sig.params (places xs)
    for q in changed do changePlace p q
    instCall p f
    refResult p asRef sig (places xs)).run s = .ok (res,out) at ok
  let post : CheckM Unit := do for q in ← changedArgs p sig.params (places xs) do changePlace p q
  have normalized : (do post; instCall p f; refResult p asRef sig (places xs)).run s = .ok (res,out) := by
    simpa only [post,bind_assoc,pure_bind] using ok
  exact ((changed_storage p sig.params xs).bind fun _ => (inst_storage p f).bind (fun _ => (ref_result_readonly p asRef sig xs).observed)) s out res normalized

theorem whole_storage (x : Name) (s out : State) (same : storage out = storage s) (ready : wholeBinding x s) : wholeBinding x out := by
  obtain ⟨v,seen,ordinary,u,m,p⟩ := ready
  refine ⟨v,?_,ordinary,u,m,p⟩
  have eq := congrArg Prod.fst same
  change out.vars = s.vars at eq
  simpa [visible,eq] using seen

end MojoGrimoire.Check.CallInput
