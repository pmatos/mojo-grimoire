import MojoGrimoireProofs.Check.ElaborationDropRead
import MojoGrimoireProofs.Check.ElaborationTypeElem

/-!
A subscript, once its index is evaluated, in two quiet states of the same
shape (`TypeCleanup.Same`), the second at a wrapping of the subscripted
place. The places a reference may be, their shapes, and the references
that a change of them invalidates read only the declared types, access
modes and origins of the bindings, and the erased form of the place
(`stripPlace`), so the subscript records the same change in both states.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem strip_rebase (o : Place) : (q : Place) → stripPlace (rebase o q) = rebase (stripPlace o) (stripPlace q)
  | .var _ => rfl
  | .field a _ | .index a _ | .transferred a => by simp only [rebase,stripPlace,strip_rebase o a]

theorem through_strip : (q : Place) → throughTransfer (stripPlace q) = throughTransfer q
  | .var _ | .transferred _ => rfl
  | .field a _ | .index a _ => by simp only [stripPlace,throughTransfer,through_strip a]

theorem shape_wraps (p : Program) {q q' : Place} (h : stripPlace q = stripPlace q') : shapeOf p q = shapeOf p q' := by
  rw [← shapeOf_strip p q,h,shapeOf_strip]

/-- The places that a place and a wrapping of it may be, in two states of
the same shape, are the same once erased. -/
theorem resolve_wraps {s lowered : State} (same : Same s lowered) {q q' : Place} (h : stripPlace q = stripPlace q') :
    (resolvePlace lowered.vars q').map stripPlace = (resolvePlace s.vars q).map stripPlace := by
  rw [resolve_same same]
  unfold resolvePlace
  rw [split_wraps h]
  split
  · simp only [List.map_map]
    apply List.map_congr_left
    intro o _
    simp only [Function.comp,strip_rebase,h]
  · simp only [List.map_cons,List.map_nil,h]

/-- Whether a value is read through a subscript that may change it. -/
theorem follows_mutable {s lowered : State} (same : Same s lowered) {q q' : Place} (h : stripPlace q = stripPlace q') :
    Follows Eq (subscriptsMutable q) (subscriptsMutable q') s lowered := by
  apply Follows.reads same
  intro b mid run
  have access := same.access (splitPlace q).1
  unfold visible at access
  unfold subscriptsMutable mayChange findVar at run ⊢
  rw [← through_strip q',← h,through_strip,← split_wraps h]
  cases t : throughTransfer q
  · simp only [t,Bool.false_eq_true,ite_false] at run ⊢
    cases run
    refine ⟨rfl,?_⟩
    have eq : (lowered.vars.find? (·.name == (splitPlace q).1)).any (·.access.subscriptsMutable) =
        (s.vars.find? (·.name == (splitPlace q).1)).any (·.access.subscriptsMutable) := by
      cases hs : s.vars.find? (·.name == (splitPlace q).1) <;>
        cases ho : lowered.vars.find? (·.name == (splitPlace q).1) <;> simp_all
    show Except.ok (((lowered.vars.find? _).any _),lowered) = _
    rw [eq]
  · simp only [t,ite_true] at run ⊢
    cases run
    exact ⟨rfl,rfl⟩

/-- Two lists whose elements are related by `R`, position by position. -/
inductive Paired {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Paired R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Paired R as bs → Paired R (a :: as) (b :: bs)

theorem Paired.same {α : Type} : (l : List α) → Paired Eq l l
  | [] => .nil
  | _ :: as => .cons rfl (Paired.same as)

theorem paired_map {α β : Type} (f : α → β) : (l1 l2 : List α) → l1.map f = l2.map f →
    Paired (fun a b => f a = f b) l1 l2
  | [], [], _ => .nil
  | _ :: as, _ :: bs, h => by
    simp only [List.map_cons,List.cons.injEq] at h
    exact .cons h.1 (paired_map f as bs h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- A loop whose body reads, in two states, elements related by `R`, and
gives the same value without changing either state. -/
theorem loop_reads {α β σ : Type} (R : α → β → Prop) (f : α → σ → CheckM (ForInStep σ))
    (g : β → σ → CheckM (ForInStep σ)) {s lowered : State}
    (step : ∀ a b, R a b → ∀ acc r mid, (f a acc).run s = .ok (r,mid) → mid = s ∧ (g b acc).run lowered = .ok (r,lowered)) :
    ∀ (l1 : List α) (l2 : List β), Paired R l1 l2 → ∀ acc r mid, (forIn l1 acc f).run s = .ok (r,mid) →
      mid = s ∧ (forIn l2 acc g).run lowered = .ok (r,lowered)
  | [], [], .nil, acc, r, mid, run => by
    simp only [List.forIn_nil] at run ⊢
    cases run; exact ⟨rfl,rfl⟩
  | a :: as, b :: bs, .cons rel rest, acc, r, mid, run => by
    rw [List.forIn_cons] at run ⊢
    obtain ⟨st,u,body,next⟩ := bind_success run
    obtain ⟨rfl,low⟩ := step a b rel acc st u body
    rw [bind_value low]
    cases st with
    | done x => cases next; exact ⟨rfl,rfl⟩
    | yield x => exact loop_reads R f g step as bs rest x r mid next

/-- `loop_reads`, followed by the same read-only continuation. -/
theorem loop_reads_bind {α β σ γ : Type} (R : α → β → Prop) (f : α → σ → CheckM (ForInStep σ))
    (g : β → σ → CheckM (ForInStep σ)) {k : σ → CheckM γ} {s lowered : State}
    (step : ∀ a b, R a b → ∀ acc r mid, (f a acc).run s = .ok (r,mid) → mid = s ∧ (g b acc).run lowered = .ok (r,lowered))
    (l1 : List α) (l2 : List β) (pairs : Paired R l1 l2) (acc : σ) {r : γ} {mid : State}
    (run : (forIn l1 acc f >>= k).run s = .ok (r,mid))
    (after : ∀ x y m, (k x).run s = .ok (y,m) → m = s ∧ (k x).run lowered = .ok (y,lowered)) :
    mid = s ∧ (forIn l2 acc g >>= k).run lowered = .ok (r,lowered) := by
  obtain ⟨x,u,loop,rest⟩ := bind_success run
  obtain ⟨rfl,low⟩ := loop_reads R f g step l1 l2 pairs acc x u loop
  rw [bind_value low]
  exact after x r mid rest

/-- `loop_reads` for one body in both states, its step given last. -/
theorem loop_reads_same {α σ : Type} {R : α → α → Prop} {f : α → σ → CheckM (ForInStep σ)} {s lowered : State}
    {l1 l2 : List α} (pairs : Paired R l1 l2) {acc r : σ} {mid : State} (run : (forIn l1 acc f).run s = .ok (r,mid))
    (step : ∀ a b, R a b → ∀ acc r mid, (f a acc).run s = .ok (r,mid) → mid = s ∧ (f b acc).run lowered = .ok (r,lowered)) :
    mid = s ∧ (forIn l2 acc f).run lowered = .ok (r,lowered) :=
  loop_reads R f f step l1 l2 pairs acc r mid run

/-- A loop whose body, in two states of the same shape, at elements related
by `R`, gives the same value and keeps the states of the same shape, the
second keeping its frame. -/
theorem loop_same {α β σ : Type} (R : α → β → Prop) (f : α → σ → CheckM (ForInStep σ))
    (g : β → σ → CheckM (ForInStep σ))
    (step : ∀ a b, R a b → ∀ s lowered, Same s lowered → ∀ acc r mid, (f a acc).run s = .ok (r,mid) →
      ∃ out, Same mid out ∧ Frame lowered out ∧ (g b acc).run lowered = .ok (r,out)) :
    ∀ (l1 : List α) (l2 : List β), Paired R l1 l2 → ∀ s lowered, Same s lowered → ∀ acc r mid,
      (forIn l1 acc f).run s = .ok (r,mid) → ∃ out, Same mid out ∧ Frame lowered out ∧ (forIn l2 acc g).run lowered = .ok (r,out)
  | [], [], .nil, s, lowered, same, acc, r, mid, run => by
    simp only [List.forIn_nil] at run ⊢
    cases run; exact ⟨lowered,same,Frame.refl _,rfl⟩
  | a :: as, b :: bs, .cons rel rest, s, lowered, same, acc, r, mid, run => by
    rw [List.forIn_cons] at run ⊢
    obtain ⟨st,u,body,next⟩ := bind_success run
    obtain ⟨out,same',frame,low⟩ := step a b rel s lowered same acc st u body
    rw [bind_value low]
    cases st with
    | done x => cases next; exact ⟨out,same',frame,rfl⟩
    | yield x =>
      obtain ⟨fin,same'',frame',low'⟩ := loop_same R f g step as bs rest u out same' x r mid next
      exact ⟨fin,same'',frame.trans frame',low'⟩

/-- `loop_same`, followed by the same continuation, which keeps two states
of the same shape so. -/
theorem loop_same_bind {α β σ γ : Type} (R : α → β → Prop) (f : α → σ → CheckM (ForInStep σ))
    (g : β → σ → CheckM (ForInStep σ)) {k : σ → CheckM γ}
    (step : ∀ a b, R a b → ∀ s lowered, Same s lowered → ∀ acc r mid, (f a acc).run s = .ok (r,mid) →
      ∃ out, Same mid out ∧ Frame lowered out ∧ (g b acc).run lowered = .ok (r,out))
    (l1 : List α) (l2 : List β) (pairs : Paired R l1 l2) (s lowered : State) (same : Same s lowered) (acc : σ)
    {r : γ} {mid : State} (run : (forIn l1 acc f >>= k).run s = .ok (r,mid))
    (after : ∀ x y m s' l', Same s' l' → (k x).run s' = .ok (y,m) →
      ∃ out, Same m out ∧ Frame l' out ∧ (k x).run l' = .ok (y,out)) :
    ∃ out, Same mid out ∧ Frame lowered out ∧ (forIn l2 acc g >>= k).run lowered = .ok (r,out) := by
  obtain ⟨x,u,loop,rest⟩ := bind_success run
  obtain ⟨out,same',frame,low⟩ := loop_same R f g step l1 l2 pairs s lowered same acc x u loop
  rw [bind_value low]
  obtain ⟨fin,same'',frame',low'⟩ := after x r mid u out same' rest
  exact ⟨fin,same'',frame.trans frame',low'⟩

theorem shape_lowered (p : Program) {s lowered : State} (same : Same s lowered) {q q' : Place}
    (h : stripPlace q = stripPlace q') {sh : Shape} {mid : State} (run : (shapeOf p q).run s = .ok (sh,mid)) :
    mid = s ∧ (shapeOf p q').run lowered = .ok (sh,lowered) := by
  have stays : mid = s := shape_readonly p q s mid sh run
  subst stays
  rw [← shape_wraps p h]
  exact ⟨rfl,shape_extends p mid lowered same.fwd q sh run⟩

/-- A change invalidates the same references in two states of the same
shape. -/
theorem invalidated_lowered (p : Program) {s lowered : State} (same : Same s lowered) (m : Shape) {ns : List Name}
    {mid : State} (run : (invalidatedBy p m).run s = .ok (ns,mid)) :
    mid = s ∧ (invalidatedBy p m).run lowered = .ok (ns,lowered) := by
  unfold invalidatedBy at run ⊢
  rw [bind_value (show (get : CheckM State).run s = .ok (s,s) from rfl)] at run
  rw [bind_value (show (get : CheckM State).run lowered = .ok (lowered,lowered) from rfl)]
  obtain ⟨acc,u,loop,done⟩ := bind_success run
  have keys := paired_map bindingKey s.vars lowered.vars same.1
  obtain ⟨rfl,low⟩ := loop_reads_same (lowered := lowered) keys loop (fun v w key acc r mid body => by
    simp only [bindingKey,Prod.mk.injEq] at key
    obtain ⟨name,_,access⟩ := key
    dsimp only at body ⊢
    rw [← name,← access]
    cases hk : v.access with
    | alias os mm ss tt =>
      simp only [hk] at body ⊢
      obtain ⟨st,u',inner,last⟩ := bind_success body
      obtain ⟨rfl,lowInner⟩ := loop_reads_same (lowered := lowered) (Paired.same os) inner
        (fun o o' eq acc r mid body => by
          subst eq
          by_cases hit : ((splitPlace o).fst == m.fst) = true
          · simp only [hit,ite_true] at body ⊢
            obtain ⟨sh,u'',shaped,rest⟩ := bind_success body
            obtain ⟨rfl,lowShape⟩ := shape_lowered p same rfl shaped
            rw [bind_value lowShape]
            by_cases inv : invalidates m sh = true
            · simp only [inv,ite_true] at rest ⊢; cases rest; exact ⟨rfl,rfl⟩
            · simp only [inv,Bool.false_eq_true,ite_false] at rest ⊢; cases rest; exact ⟨rfl,rfl⟩
          · simp only [hit,Bool.false_eq_true,ite_false] at body ⊢
            cases body; exact ⟨rfl,rfl⟩)
      rw [bind_value lowInner]
      cases last; exact ⟨rfl,rfl⟩
    | _ =>
      simp only [hk] at body ⊢
      cases body; exact ⟨rfl,rfl⟩)
  rw [bind_value low]
  cases done
  exact ⟨rfl,rfl⟩

/-- A subscript's check that a change since its location did not
invalidate it, in two quiet states of the same shape, at a place and a
wrapping of it. In a quiet state only the shapes are computed. -/
theorem unchanged_lowered (p : Program) {s lowered : State} (same : Same s lowered) (quiet : Silent lowered)
    {q q' : Place} (h : stripPlace q = stripPlace q') (k : Nat) {mid : State}
    (run : (requireUnchanged p q k).run s = .ok ((),mid)) :
    mid = s ∧ (requireUnchanged p q' k).run lowered = .ok ((),lowered) := by
  have changes : lowered.changes = s.changes := by rw [same.2]
  unfold requireUnchanged at run ⊢
  rw [bind_value (show (get : CheckM State).run s = .ok (s,s) from rfl)] at run
  rw [bind_value (show (get : CheckM State).run lowered = .ok (lowered,lowered) from rfl),changes]
  by_cases empty : (s.changes.drop k).isEmpty = true
  · simp only [empty,ite_true] at run ⊢
    cases run; exact ⟨rfl,rfl⟩
  · simp only [empty,Bool.false_eq_true,ite_false] at run ⊢
    have pairs := paired_map stripPlace _ _ (resolve_wraps same h).symm
    refine loop_reads_bind (fun a b => stripPlace a = stripPlace b) _ _ ?_ _ _ pairs _ run
      (fun x y m done => by cases done; exact ⟨rfl,rfl⟩)
    intro a b eq acc r mid body
    obtain ⟨sh,u,shaped,rest⟩ := bind_success body
    obtain ⟨rfl,lowShape⟩ := shape_lowered p same eq shaped
    rw [bind_value lowShape]
    split at rest
    next hit =>
      rw [ite_eq_left hit]
      have skip : (flowThrow (CheckError.invalidatedReference q')).run lowered = .ok ((),lowered) :=
        skip_flow lowered quiet .uses _
      obtain ⟨_,u',thrown,done⟩ := bind_success rest
      have : u' = u := throw_readonly .uses _ u u' () thrown
      subst this
      rw [bind_value skip]
      cases done; exact ⟨rfl,rfl⟩
    next hit =>
      rw [ite_eq_right hit]
      cases rest; exact ⟨rfl,rfl⟩

/-- Changing the same fields other than the bindings of two states of the
same shape keeps them of the same shape. -/
theorem Same.modify {s lowered : State} (same : Same s lowered) (f : State → State)
    (keeps : ∀ st, (f st).vars = st.vars) (commutes : ∀ st vs, f {st with vars := vs} = {f st with vars := vs}) :
    Same (f s) (f lowered) := by
  refine ⟨by rw [keeps,keeps]; exact same.1,?_⟩
  rw [keeps]
  conv => lhs; rw [same.2]
  exact commutes s lowered.vars

/-- Recording a change of a place and of a wrapping of it, in two states of
the same shape, keeps them of the same shape. -/
theorem record_lowered (p : Program) {s lowered : State} (same : Same s lowered) {q q' : Place}
    (h : stripPlace q = stripPlace q') (apart : Bool) {mid : State}
    (run : (recordChange p q apart).run s = .ok ((),mid)) :
    ∃ out, Same mid out ∧ Frame lowered out ∧ (recordChange p q' apart).run lowered = .ok ((),out) := by
  unfold recordChange at run ⊢
  rw [bind_value (show (get : CheckM State).run s = .ok (s,s) from rfl)] at run
  rw [bind_value (show (get : CheckM State).run lowered = .ok (lowered,lowered) from rfl)]
  have pairs := paired_map stripPlace _ _ (resolve_wraps same h).symm
  refine loop_same_bind (fun a b => stripPlace a = stripPlace b) _ _ ?_ _ _ pairs s lowered same _ run
    (fun x y m s' l' same' done => by cases done; exact ⟨l',same',Frame.refl _,rfl⟩)
  intro a b eq s1 l1 same1 acc r m body
  obtain ⟨sh,u,shaped,rest1⟩ := bind_success body
  obtain ⟨e1,lowShape⟩ := shape_lowered p same1 eq shaped
  rw [e1] at rest1
  obtain ⟨ns,u',inval,rest2⟩ := bind_success rest1
  obtain ⟨e2,lowInval⟩ := invalidated_lowered p same1 sh inval
  rw [e2] at rest2
  rw [bind_value lowShape,bind_value lowInval]
  obtain ⟨_,u'',modified,done⟩ := bind_success rest2
  cases modified
  cases done
  let f := fun st : State => if apart = true then {st with interior := union st.interior ns, changes := st.changes ++ [sh]}
    else {st with stale := union st.stale ns, changes := st.changes ++ [sh]}
  refine ⟨f l1,?_,⟨by cases apart <;> exact Aligned.refl _,by cases apart <;> rfl,by cases apart <;> rfl,by cases apart <;> rfl⟩,rfl⟩
  exact same1.modify f (fun st => by cases apart <;> rfl) (fun st vs => by cases apart <;> rfl)

/-- A subscript, once its index is evaluated, at a place and at a wrapping
of it, in two quiet states of the same shape. -/
theorem follows_subscript (p : Program) {s lowered : State} (same : Same s lowered) (quiet : Silent lowered)
    {q q' : Place} (h : stripPlace q = stripPlace q') (k : Nat) :
    Follows Eq (subscript p q k) (subscript p q' k) s lowered := by
  intro x mid run
  unfold subscript at run ⊢
  obtain ⟨_,u,unchanged,rest1⟩ := bind_success run
  obtain ⟨e1,lowUnchanged⟩ := unchanged_lowered p same quiet h k unchanged
  rw [e1] at rest1
  rw [bind_value lowUnchanged]
  obtain ⟨b,u',mutable,rest2⟩ := bind_success rest1
  obtain ⟨_,out,eqb,_,_,lowMutable⟩ := follows_mutable same h b u' mutable
  have e2 : u' = s := by
    unfold subscriptsMutable at mutable
    split at mutable <;> (cases mutable; rfl)
  have e3 : out = lowered := by
    unfold subscriptsMutable at lowMutable
    split at lowMutable <;> (cases lowMutable; rfl)
  rw [e2] at rest2
  rw [e3,← eqb] at lowMutable
  rw [bind_value lowMutable]
  cases b with
  | false =>
    simp only [↓reduceIte,Bool.false_eq_true] at rest2 ⊢
    cases rest2
    exact ⟨_,_,by trivial,same,Frame.refl _,rfl⟩
  | true =>
    simp only [↓reduceIte] at rest2 ⊢
    obtain ⟨t,u'',typed,rest3⟩ := bind_success rest2
    have e4 : u'' = s := type_readonly p q s u'' t typed
    rw [e4] at rest3 typed
    have lowTyped : (placeTy p q').run lowered = .ok (t,lowered) := by
      rw [← placeTy_wraps p h]; exact preserves_place p s lowered s q t same.fwd typed
    rw [bind_value lowTyped]
    cases t <;> simp only [↓reduceIte,Bool.false_eq_true] at rest3 ⊢
    case array =>
      obtain ⟨out',same',frame,low⟩ := record_lowered p same h true rest3
      exact ⟨_,out',by trivial,same',frame,low⟩
    all_goals (cases rest3; exact ⟨_,_,by trivial,same,Frame.refl _,rfl⟩)

end MojoGrimoire.Check.TypeCleanup
