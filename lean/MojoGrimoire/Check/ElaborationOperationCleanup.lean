import MojoGrimoire.Check.ElaborationRootCleanup

/-!
Strict destruction before and after the evaluation of a non-binary
operation. The pre-operation schedule must be empty for free and
method calls. The last-use transformation partitions the eligible
roots by parameter, reference origin and hidden temporary.
-/

namespace MojoGrimoire.Check.RootCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame

/-- Whether this outer expression has no free or method call to enter. -/
def noCall : Expr → Bool
  | .call .. | .method .. => false
  | _ => true

theorem pre_noCall (terms : Program) (e : Expr) (pre : List Place) (target : Option Place) (nocall : pre = [] ∨ noCall e = true) :
  checkPreCall terms e pre target = (do let _ ← endDrops terms pre .noneType; pure ()) := by
  cases pre with
  | nil => simp [checkPreCall,endDrops]
  | cons q qs =>
    have plain : noCall e = true := nocall.elim (by intro eq; cases eq) id
    cases e <;> first | contradiction | simp [checkPreCall] | (simp [noCall] at plain)

theorem recheck_before_after (terms : Program) (s mid : State) (e : Expr) (asRef : Bool) (target : Option Place)
    (pre early post : List Place) (t : Ty) (plain : ∀ op a b, e ≠ .binary op a b) (nocall : pre = [] ∨ noCall e = true)
    (value : (checkExprAs terms asRef e false target).run s = .ok (t,mid))
    (available : Available (pre ++ (early ++ post)) mid) (phase : mid.phase ≠ .inst) :
  ∃ finalState, Consumed (pre ++ (early ++ post)) mid finalState ∧
    (checkExprAs terms asRef (withDropsOf e pre early post) false target).run s = .ok (t,finalState) := by
  have unique := List.nodup_append.mp available.1
  have left (q : Place) (mem : q ∈ pre) := available.2 q (List.mem_append_left _ mem)
  obtain ⟨afterPre,first,runPre⟩ := end_roots terms mid pre .noneType none left unique.1 phase
  have right (q : Place) (mem : q ∈ early ++ post) : Ready q afterPre := by
    obtain ⟨y,ty,hs,ts,rfl,vis⟩ := available.2 q (List.mem_append_right _ mem)
    have outside (wrong : Place.var y ∈ pre) : False := unique.2.2 _ wrong _ mem rfl
    exact ⟨y,ty,hs,ts,rfl,(first.keeps y outside).trans vis⟩
  obtain ⟨out,second,runPost⟩ := end_roots terms afterPre (early ++ post) t none right unique.2.1 (first.phase ▸ phase)
  by_cases empty : (pre.isEmpty && early.isEmpty && post.isEmpty) = true
  · simp only [Bool.and_eq_true,List.isEmpty_iff] at empty
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := empty
    exact ⟨mid,.done mid,value⟩
  · refine ⟨out,first.append second,?_⟩
    simp only [withDropsOf,ite_eq_right_of_eq_false _ _ (eq_false empty)]
    rw [checkExprAs.eq_22 _ _ _ _ _ _ _ _ _ plain]
    simp only [checkCleanup,Bool.false_and,Bool.false_eq_true,ite_false,pre_noCall terms e pre target nocall,bind_assoc,pure_bind]
    rw [StateT.run_bind,value]
    change (do let _ ← endDrops terms pre .noneType; endDrops terms (early ++ post) t).run mid = _
    rw [StateT.run_bind,runPre]
    exact runPost

/-- Check the exact release order and expression returned by the ownership pass.
Binary operators have a separate rule. When a free or method call has
pre-call releases, it must also validate the arguments still borrowed. -/
theorem opAt_rechecks (ctx : Ctx) (terms : Program) (top : Bool) (src e : Expr) (u pre post inner moved : List Place)
    (s mid : State) (asRef : Bool) (target : Option Place) (t : Ty) (plain : ∀ op a b, e ≠ .binary op a b) (nocall : pre = [] ∨ noCall e = true)
    (value : (checkExprAs terms asRef e false target).run s = .ok (t,mid)) (ready : Available (pre ++ post) mid) (stage : mid.phase ≠ .inst) :
    ∃ (due : List Place) (out : State), (Elaborated.opAt ctx top src e u pre post inner moved).dropped = due ++ inner ∧ Consumed due mid out ∧
      (checkExprAs terms asRef (Elaborated.opAt ctx top src e u pre post inner moved).out false target).run s = .ok (t,out) := by
  let ds := if top then diff post (locSlots ctx.prog ctx.sl ctx.env src) else post
  have postReady : Available post mid := ⟨(List.nodup_append.mp ready.1).2.1,fun _ h => ready.2 _ (List.mem_append_right _ h)⟩
  have allowed : Available ds mid := by cases top <;> first | exact postReady | exact postReady.filter _
  have sub : ∀ q ∈ ds, q ∈ post := by
    intro q h
    cases top
    · exact h
    · exact (List.mem_filter.mp h).1
  let early := (splitPost ctx ds).1
  let later := if top then (splitPost ctx ds).2.filter (tempsIn e).contains else (splitPost ctx ds).2
  have selected : Available (early ++ later) mid := by
    unfold early later splitPost
    rw [List.partition_eq_filter_filter]
    cases top with
    | true => exact allowed.partition _ _
    | false => simpa [Function.comp_def] using allowed.partition ctx.params.contains (fun _ => true)
  have subset : ∀ q ∈ early ++ later, q ∈ post := by
    intro q h
    apply sub
    rcases List.mem_append.mp h with left | right
    · unfold early splitPost at left
      rw [List.partition_eq_filter_filter] at left
      exact (List.mem_filter.mp left).1
    · unfold later splitPost at right
      rw [List.partition_eq_filter_filter] at right
      cases top with
      | false => exact (List.mem_filter.mp right).1
      | true => exact (List.mem_filter.mp (List.mem_filter.mp right).1).1
  obtain ⟨out,frame,checked⟩ := recheck_before_after terms s mid e asRef target pre early later t plain nocall value
    (ready.append_subset selected subset) stage
  exact ⟨pre ++ (early ++ later),out,by simp [Elaborated.opAt,Elaborated.op,early,later,ds,List.append_assoc],frame,checked⟩

end MojoGrimoire.Check.RootCleanup
