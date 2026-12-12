import MojoGrimoire.Check.ElaborationRootCleanup

/-!
Strict destruction before and after the evaluation of a non-binary
operation. An operation with a pre-call schedule
additionally validates its retained arguments at entry. The last-use transformation partitions the eligible
roots by parameter, reference origin and hidden temporary.
-/

namespace MojoGrimoire.Check.RootCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame

/-- Whether this outer expression enters a call or a method call, whose
cleanup depends on its receiver; a copy's does not. -/
def noCall : Expr → Bool
  | .call .. | .method .. => false
  | _ => true

/-- Whether the pre-operation group of `e` is destroyed plainly, with no
target through a reference: it is empty, or `e` is neither a call, a method
call nor a copy, whose pre group releases the target in place. -/
def prePlain (pre : List Place) (e : Expr) : Bool :=
  pre.isEmpty || (noCall e && !(e matches .copy ..))

theorem pre_noCall (terms : Program) (e : Expr) (pre : List Place) (target : Option Place) (plain : prePlain pre e = true) :
  checkPreCall terms e pre target = (do let _ ← endDrops terms pre .noneType; pure ()) := by
  cases pre with
  | nil => simp [checkPreCall,endDrops]
  | cons q qs =>
    have h := plain
    simp only [prePlain,List.isEmpty_cons,Bool.false_or,Bool.and_eq_true] at h
    have nocall : noCall e = true := h.1
    cases e with
    | call f args | method p m args => simp [noCall] at nocall
    | copy p => simp at h
    | int n | bool b | str t | place p | transfer p | unary op a | binary op a b | list t es
    | listInit t es | withDrops x pre early post | temp x v | funRef _ | callValue _ _ _ => simp [checkPreCall]

/-- A non-call with any pre-operation list, and a call with an empty list,
only has to end the selected roots before the operation. -/
theorem end_pre (terms : Program) (s : State) (e : Expr) (pre : List Place) (target : Option Place)
    (plain : prePlain pre e = true) (ready : Available pre s) (phase : s.phase ≠ .inst) :
    ∃ out, Consumed pre s out ∧ (checkPreCall terms e pre target).run s = .ok ((),out) := by
  obtain ⟨out,frame,ended⟩ := end_roots terms s pre .noneType none ready.2 ready.1 phase
  exact ⟨out,frame,by rw [pre_noCall terms e pre target plain,StateT.run_bind,ended]; rfl⟩

theorem recheck_with_pre (terms : Program) (start mid : State) (e : Expr) (asRef : Bool) (target : Option Place) (pre early post : List Place) (t : Ty)
    (plain : ∀ op a b, e ≠ .binary op a b) (value : (checkExprAs terms asRef e false target).run start = .ok (t,mid)) (phase : mid.phase ≠ .inst)
    (available : Available (pre ++ (early ++ post)) mid)
    (releases : ∃ after, Consumed pre mid after ∧ (checkPreCall terms e pre target).run mid = .ok ((),after)) :
    ∃ out, Consumed (pre ++ (early ++ post)) mid out ∧ (checkExprAs terms asRef (withDropsOf e pre early post) false target).run start = .ok (t,out) := by
  obtain ⟨afterPre,first,runPre⟩ := releases
  have later (q) (mem : q ∈ early ++ post) : Ready q afterPre := by
    obtain ⟨x,ty,held,touched,rfl,vis⟩ := available.2 q (List.mem_append_right _ mem)
    have untouched (bad : Place.var x ∈ pre) : False := (List.nodup_append.mp available.1).2.2 _ bad _ mem rfl
    exact ⟨x,ty,held,touched,rfl,(first.keeps x untouched).trans vis⟩
  obtain ⟨out,last,runPost⟩ := end_roots terms afterPre (early ++ post) t none later (List.nodup_append.mp available.1).2.1 (first.phase ▸ phase)
  by_cases empty : (pre.isEmpty && early.isEmpty && post.isEmpty) = true
  · simp only [Bool.and_eq_true,List.isEmpty_iff] at empty
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := empty
    exact ⟨mid,.done mid,value⟩
  · refine ⟨out,first.append last,?_⟩
    simp only [withDropsOf,ite_eq_right empty]
    rw [checkExprAs.eq_22]
    · simp only [checkCleanup,Bool.false_and,Bool.false_eq_true,ite_false,StateT.run_bind,value]
      change (do checkPreCall terms e pre target; endDrops terms (early ++ post) t).run mid = _
      rw [StateT.run_bind,runPre]
      exact runPost
    · exact plain

theorem recheck_before_after (terms : Program) (s mid : State) (e : Expr) (asRef : Bool) (target : Option Place)
    (pre early post : List Place) (t : Ty) (plain : ∀ op a b, e ≠ .binary op a b) (entry : prePlain pre e = true)
    (value : (checkExprAs terms asRef e false target).run s = .ok (t,mid))
    (available : Available (pre ++ (early ++ post)) mid) (phase : mid.phase ≠ .inst) :
  ∃ finalState, Consumed (pre ++ (early ++ post)) mid finalState ∧
    (checkExprAs terms asRef (withDropsOf e pre early post) false target).run s = .ok (t,finalState) := by
  apply recheck_with_pre terms s mid e asRef target pre early post t plain value phase available
  exact end_pre terms mid e pre target entry ⟨(List.nodup_append.mp available.1).1,fun q h => available.2 q (List.mem_append_left _ h)⟩ phase

theorem opAt_with_pre (ctx : Ctx) (terms : Program) (top : Bool) (src e : Expr) (u pre post inner moved : List Place)
    (s mid : State) (asRef : Bool) (target : Option Place) (t : Ty) (plain : ∀ op a b, e ≠ .binary op a b)
    (value : (checkExprAs terms asRef e false target).run s = .ok (t,mid)) (ready : Available (pre ++ post) mid) (stage : mid.phase ≠ .inst)
    (releases : ∃ after, Consumed pre mid after ∧ (checkPreCall terms e pre target).run mid = .ok ((),after)) :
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
  let pred : Place → Bool := fun q => (tempsIn e).contains q || (ctx.indexOwned && ctx.owned.contains q)
  let later := if top then (splitPost ctx ds).2.filter pred else (splitPost ctx ds).2
  have filter_right : ∀ {a b : List Place}, Available (a ++ b) mid → Available (a ++ b.filter pred) mid := by
    intro a b h
    obtain ⟨ha, hb, sep⟩ := List.nodup_append.mp h.1
    refine ⟨List.nodup_append.mpr ⟨ha, hb.sublist List.filter_sublist,
      fun x hx y hy => sep x hx y (List.mem_filter.mp hy).1⟩, ?_⟩
    intro q hq
    rcases List.mem_append.mp hq with m | m
    · exact h.2 q (List.mem_append_left _ m)
    · exact h.2 q (List.mem_append_right _ (List.mem_filter.mp m).1)
  have filter_true : ∀ {l : List Place}, l.filter (fun _ => true) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp [ih]
  have selected : Available (early ++ later) mid := by
    unfold early later splitPost
    rw [List.partition_eq_filter_filter]
    cases top with
    | true =>
      simpa only [Function.comp_def, Prod.fst, Prod.snd, ite_true, filter_true] using
        filter_right (allowed.partition ctx.params.contains (fun _ => true))
    | false => simpa [Function.comp_def] using allowed.partition ctx.params.contains (fun _ => true)
  have subset : ∀ q ∈ early ++ later, q ∈ post := by
    intro q h
    rcases List.mem_append.mp h with left | right
    · apply sub
      unfold early splitPost at left
      rw [List.partition_eq_filter_filter] at left
      exact (List.mem_filter.mp left).1
    · cases top with
      | false =>
        apply sub
        simp only [later, Bool.false_eq_true, ite_false] at right
        unfold splitPost at right
        rw [List.partition_eq_filter_filter] at right
        exact (List.mem_filter.mp right).1
      | true =>
        apply sub
        have h1 := (List.mem_filter.mp right).1
        unfold splitPost at h1
        rw [List.partition_eq_filter_filter] at h1
        exact (List.mem_filter.mp h1).1
  obtain ⟨out,frame,checked⟩ := recheck_with_pre terms s mid e asRef target pre early later t plain value stage
    (ready.append_subset selected subset) releases
  exact ⟨pre ++ (early ++ later),out,by simp [Elaborated.opAt,Elaborated.op,early,later,ds,pred,List.append_assoc],frame,checked⟩

/-- Check the exact release order and expression returned by the ownership pass.
Binary operators have a separate rule. When a free or method call has
pre-call releases, it must also validate the arguments still borrowed. -/
theorem opAt_rechecks (ctx : Ctx) (terms : Program) (top : Bool) (src e : Expr) (u pre post inner moved : List Place)
    (s mid : State) (asRef : Bool) (target : Option Place) (t : Ty) (plain : ∀ op a b, e ≠ .binary op a b) (entry : prePlain pre e = true)
    (value : (checkExprAs terms asRef e false target).run s = .ok (t,mid)) (ready : Available (pre ++ post) mid) (stage : mid.phase ≠ .inst) :
    ∃ (due : List Place) (out : State), (Elaborated.opAt ctx top src e u pre post inner moved).dropped = due ++ inner ∧ Consumed due mid out ∧
      (checkExprAs terms asRef (Elaborated.opAt ctx top src e u pre post inner moved).out false target).run s = .ok (t,out) := by
  apply opAt_with_pre ctx terms top src e u pre post inner moved s mid asRef target t plain value ready stage
  exact end_pre terms mid e pre target entry ⟨(List.nodup_append.mp ready.1).1,fun q h => ready.2 q (List.mem_append_left _ h)⟩ stage

end MojoGrimoire.Check.RootCleanup
