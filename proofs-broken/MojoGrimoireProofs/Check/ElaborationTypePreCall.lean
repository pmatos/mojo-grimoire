import MojoGrimoireProofs.Check.ElaborationTypeLocs
import MojoGrimoireProofs.Check.ElaborationCallBorrow

/-!
Releases before a call or a method call in the type pass, including the
release of the old target of an assignment through a local reference. The
locations that the callee borrows are read once the releases are done; in a
quiet state such a read only needs the place typed and the origins of a
reference visible, and an in-place release only needs those locations apart
from the target's.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput CallBorrow

theorem Readable.extends {p : Program} {s out : State} {q : Place} (h : Readable p s q) (frame : Extends s out) :
    Readable p out q := by
  obtain ⟨v,t,seen,typed,origins⟩ := h
  obtain ⟨w,look,_,access⟩ := frame _ v seen
  refine ⟨w,t,look,preserves_place p s out s q t frame typed,?_⟩
  intro os m sub tmp kind o mem
  obtain ⟨u,found⟩ := origins os m sub tmp (access.symm.trans kind) o mem
  obtain ⟨u',found',_,_⟩ := frame _ u found
  exact ⟨u',found'⟩

theorem readable_reads (p : Program) (s : State) (quiet : Silent s) (ps : List Place) (ready : ∀ q ∈ ps, Readable p s q) :
    (forIn ps PUnit.unit fun q (_ : PUnit) => do
      discard (readPlace p q); pure (ForInStep.yield PUnit.unit) : CheckM PUnit).run s = .ok (.unit,s) := by
  induction ps with
  | nil => rfl
  | cons q rest ih =>
    obtain ⟨v,t,seen,typed,origins⟩ := ready q List.mem_cons_self
    have read := quiet_read p s q t v quiet typed seen origins
    have disc : (discard (readPlace p q) : CheckM PUnit).run s = .ok ((),s) := by
      show (StateT.map _ (readPlace p q)).run s = _
      unfold StateT.map
      simp only [StateT.run] at read ⊢
      rw [read]; rfl
    rw [List.forIn_cons,StateT.run_bind,bind_value disc]
    exact ih fun u h => ready u (List.mem_cons_of_mem _ h)

theorem Borrows.same {p : Program} {s out : State} {R : List Place} {e : Expr} (h : Borrows p s R e)
    (frame : Same s out) : Borrows p out R e := by
  match e, h with
  | .place q, ⟨ready,apart⟩ => exact ⟨ready.extends frame.fwd,by rw [resolve_same frame]; exact apart⟩
  | .temp x _, ready => exact ready.extends frame.fwd
  | .int _, h | .bool _, h | .str _, h | .transfer _, h | .copy _, h | .call .., h | .method .., h
    | .unary .., h | .binary .., h | .list .., h | .listInit .., h | .withDrops .., h =>
    obtain ⟨ls,located,ready,apart⟩ := h
    obtain ⟨r,hs,ho⟩ := locsOf_agrees frame p _
    rw [located] at hs
    cases hs
    exact ⟨ls,ho,fun l mem => (ready l mem).extends frame.fwd,apart⟩

theorem captured_loop (p : Program) (s : State) (quiet : Silent s) (act : CheckM (List Place)) (ls : List Place)
    (located : act.run s = .ok (ls,s)) (ready : ∀ l ∈ ls, Readable p s l) :
    (do let ps ← act
        let _ ← forIn ps PUnit.unit fun q (_ : PUnit) => do
          discard (readPlace p q); pure (ForInStep.yield PUnit.unit)
        pure () : CheckM Unit).run s = .ok ((),s) := by
  rw [bind_value located,bind_value (readable_reads p s quiet ls ready)]
  rfl

theorem borrow_read (p : Program) (s : State) (R : List Place) (quiet : Silent s) (e : Expr) (h : Borrows p s R e) :
    (readCaptured p e).run s = .ok ((),s) := by
  match e, h with
  | .place q, ⟨ready,_⟩ => exact captured_loop p s quiet (pure [q]) [q] rfl (by simpa using ready)
  | .temp x _, ready => exact captured_loop p s quiet (pure [.var x]) [.var x] rfl (by simpa [Borrows] using ready)
  | .int _, h | .bool _, h | .str _, h | .transfer _, h | .copy _, h | .call .., h | .method .., h
    | .unary .., h | .binary .., h | .list .., h | .listInit .., h | .withDrops .., h =>
    obtain ⟨ls,located,ready,_⟩ := h
    exact captured_loop p s quiet _ ls located ready

/-- Every location the callee borrows at entry is read, and none overlaps
the locations `R` that an in-place release ended. -/
theorem quiet_borrows (p : Program) (params : List Param) (args : List Expr) (R : List Place) (s : State)
    (quiet : Silent s)
    (each : ∀ prm arg, (prm,arg) ∈ params.zip args → retainedAtEntry p prm arg = true → Borrows p s R arg) :
    (readBorrowingArgs p params args R).run s = .ok ((),s) := by
  induction params generalizing args with
  | nil => simp [readBorrowingArgs]; rfl
  | cons prm ps ih =>
    cases args with
    | nil => simp [readBorrowingArgs]; rfl
    | cons a rest =>
      have next := ih rest (fun prm arg mem => each prm arg (List.mem_cons_of_mem _ mem))
      simp only [readBorrowingArgs,List.zip_cons_cons,List.forIn_cons] at next ⊢
      conv =>
        lhs
        pattern (ite _ _ _)
        change (ite (retainedAtEntry p prm a = true) _ _)
      by_cases uses : retainedAtEntry p prm a = true
      · have h := each prm a List.mem_cons_self uses
        simp only [ite_eq_left uses,bind_assoc,StateT.run_bind,borrow_read p s R quiet a h]
        cases hR : R.isEmpty
        · match a, h with
          | .place q, ⟨_,apart⟩ =>
            have none := apart_none R (resolvePlace s.vars q) apart
            have getS : (get : CheckM State).run s = .ok (s,s) := rfl
            rw [ok_bind]
            simp only [hR,Bool.false_eq_true,ite_false,pure_bind] at next ⊢
            rw [StateT.run_bind,getS,ok_bind]
            simp only [none]
            rw [StateT.run_pure]
            simp only [pure_bind]
            rw [StateT.run_bind] at next
            exact next
          | .int _, h | .bool _, h | .str _, h | .transfer _, h | .copy _, h | .call .., h | .method .., h
            | .unary .., h | .binary .., h | .list .., h | .listInit .., h | .withDrops .., h =>
            obtain ⟨ls,located,_,apart⟩ := h
            have none := apart_none R ls apart
            rw [ok_bind]
            simp only [hR,Bool.false_eq_true,ite_false,pure_bind] at next ⊢
            rw [StateT.run_bind,located,ok_bind]
            simp only [none]
            rw [StateT.run_pure]
            simp only [pure_bind]
            rw [StateT.run_bind] at next
            exact next
          | .temp x v, _ =>
            have located : (locsOf p (.temp x v)).run s = .ok ([],s) := rfl
            rw [ok_bind]
            simp only [hR,Bool.false_eq_true,ite_false,pure_bind] at next ⊢
            rw [StateT.run_bind,located,ok_bind]
            simp only [List.find?_nil]
            rw [StateT.run_pure]
            simp only [pure_bind]
            rw [StateT.run_bind] at next
            exact next
        · rw [ok_bind]
          simp only [hR,ite_true] at next ⊢
          rw [StateT.run_pure]
          simp only [pure_bind]
          rw [StateT.run_bind] at next
          exact next
      · simp only [ite_eq_right uses,pure_bind]
        exact next

/-- In a quiet state outside instantiation, the releases due before a free
call, including the in-place release of the old target of an assignment
through a local reference, keep every visible declaration, and every
location the callee borrows is still read at entry. -/
theorem pre_call (p : Program) (s : State) (f : Name) (args : List Expr) (pre : List Place) (target : Option Place)
    (quiet : Silent s) (phase : s.phase ≠ .inst) (planned : Schedule p s target pre)
    (aimed : ∀ t, target = some t → ∃ v, visible (splitPlace t).1 s = some v)
    (borrows : ∀ sig, callSig p f = .ok sig → ∀ prm arg, (prm,arg) ∈ sig.params.zip args →
      retainedAtEntry p prm arg = true → Borrows p s (Replaced s target pre) arg) :
    ∃ out, Same s out ∧ (checkPreCall p (.call f args) pre target).run s = .ok ((),out) := by
  cases pre with
  | nil => exact ⟨s,Same.refl s,by simp [checkPreCall]; rfl⟩
  | cons d ds =>
    obtain ⟨mid,frame,ended⟩ := end_target p s (d :: ds) .noneType target quiet phase planned
    refine ⟨mid,frame,?_⟩
    have reads : ((match callSig p f with
        | .ok sig => readBorrowingArgs p sig.params args (Replaced mid target (d :: ds))
        | _ => pure ()) : CheckM Unit).run mid = .ok ((),mid) := by
      cases h : callSig p f with
      | error e => rfl
      | ok sig =>
        rw [replaced_same frame]
        exact quiet_borrows p sig.params args _ mid (frame.silent quiet)
          (fun prm arg mem uses => (borrows sig h prm arg mem uses).same frame)
    simp only [checkPreCall,List.isEmpty_cons,Bool.false_eq_true,ite_false,ite_true]
    rw [StateT.run_bind,ended]
    exact pre_borrows mid target (d :: ds) (frame.aimed aimed)
      (fun R => match callSig p f with | .ok sig => readBorrowingArgs p sig.params args R | _ => pure ()) reads

/-- The method-call form of `pre_call`: the receiver is typed, and it is
borrowed through its `self` parameter like any other argument. -/
theorem pre_method (p : Program) (s : State) (q : Place) (m : Name) (args : List Expr) (pre : List Place)
    (target : Option Place) (ty : Ty) (quiet : Silent s) (phase : s.phase ≠ .inst) (planned : Schedule p s target pre)
    (aimed : ∀ t, target = some t → ∃ v, visible (splitPlace t).1 s = some v)
    (receiver : (placeTy p q).run s = .ok (ty,s))
    (borrows : ∀ sig, methodSig p ty m args.length = .ok sig → ∀ prm arg, (prm,arg) ∈ sig.allParams.zip (.place q :: args) →
      retainedAtEntry p prm arg = true → Borrows p s (Replaced s target pre) arg) :
    ∃ out, Same s out ∧ (checkPreCall p (.method q m args) pre target).run s = .ok ((),out) := by
  cases pre with
  | nil => exact ⟨s,Same.refl s,by simp [checkPreCall]; rfl⟩
  | cons d ds =>
    obtain ⟨mid,frame,ended⟩ := end_target p s (d :: ds) .noneType target quiet phase planned
    refine ⟨mid,frame,?_⟩
    let finish (R : List Place) : CheckM Unit := do
      match methodSig p (← placeTy p q) m args.length with
      | .ok sig => readBorrowingArgs p sig.allParams (.place q :: args) R
      | _ => pure ()
    have reads : (finish (Replaced mid target (d :: ds))).run mid = .ok ((),mid) := by
      have typed := preserves_place p s mid s q ty frame.fwd receiver
      show (do let t ← placeTy p q; _ : CheckM Unit).run mid = _
      rw [bind_value typed]
      cases h : methodSig p ty m args.length with
      | error e => rfl
      | ok sig =>
        dsimp only
        rw [replaced_same frame]
        exact quiet_borrows p sig.allParams (.place q :: args) _ mid (frame.silent quiet)
          (fun prm arg mem uses => (borrows sig h prm arg mem uses).same frame)
    simp only [checkPreCall,List.isEmpty_cons,Bool.false_eq_true,ite_false,ite_true]
    rw [StateT.run_bind,ended]
    exact pre_borrows mid target (d :: ds) (frame.aimed aimed) finish reads

/-- A call or a method call with any releases before it and after it, the
before-call ones including an in-place release, gives the type of its
accepted unwrapped check and keeps every visible declaration. -/
theorem wrapped_call (p : Program) (s mid : State) (e : Expr) (asRef : Bool) (target : Option Place)
    (pre early post : List Place) (t : Ty) (plain : ∀ op a b, e ≠ .binary op a b)
    (value : (checkExprAs p asRef e false target).run s = .ok (t,mid)) (quiet : Silent mid) (phase : mid.phase ≠ .inst)
    (entered : ∃ start, Same mid start ∧ (checkPreCall p e pre target).run mid = .ok ((),start))
    (eligible : ∀ q ∈ early ++ post, Legal p mid q) :
    ∃ out, Same mid out ∧ (checkExprAs p asRef (withDropsOf e pre early post) false target).run s = .ok (t,out) := by
  obtain ⟨start,first,opened⟩ := entered
  obtain ⟨out,last,closed⟩ := end_target p start (early ++ post) t none (first.silent quiet) (first.phase phase)
    (.inl fun q h => (eligible q h).extends first.fwd)
  by_cases empty : (pre.isEmpty && early.isEmpty && post.isEmpty) = true
  · simp only [Bool.and_eq_true,List.isEmpty_iff] at empty
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := empty
    exact ⟨mid,Same.refl mid,value⟩
  refine ⟨out,first.trans last,?_⟩
  simp only [withDropsOf,ite_eq_right empty]
  rw [checkExprAs.eq_22]
  · simp only [checkCleanup,Bool.false_and,Bool.false_eq_true,ite_false,StateT.run_bind,value]
    change (do checkPreCall p e pre target; endDrops p (early ++ post) t).run mid = _
    rw [bind_value opened]; exact closed
  · exact plain

end MojoGrimoire.Check.TypeCleanup
