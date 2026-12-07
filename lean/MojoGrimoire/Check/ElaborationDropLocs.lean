import MojoGrimoire.Check.ElaborationDropPass

/-!
The places that an operand is read from, at an operand and a wrapping of
it (`Wraps`), in two states of the same shape. Elaboration's releases do
not change where an operand points: a located operand of a wrapping has
the origins of the source operand once the releases in their indices are
erased, and may be changed through exactly when it may (`locOf_wraps`),
it is read late exactly when the source is (`lateCall_wraps`), and the
places it is read from late are the source's, erased (`lateLocs_wraps`).
Each of these checks leaves its state as it was and never fails, so the
two are related by `Relates`.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- Two checks that each succeed and leave their own state as it was, with
values related by `R`. -/
def Relates {α β : Type} (R : α → β → Prop) (act : CheckM α) (act' : CheckM β) (s lowered : State) : Prop :=
  ∃ a b, act.run s = .ok (a,s) ∧ act'.run lowered = .ok (b,lowered) ∧ R a b

theorem Relates.ret {α β : Type} {R : α → β → Prop} {a : α} {b : β} (s lowered : State) (r : R a b) :
    Relates R (pure a : CheckM α) (pure b : CheckM β) s lowered := ⟨a,b,rfl,rfl,r⟩

theorem Relates.bind {α α' β β' : Type} {R : α → α' → Prop} {S : β → β' → Prop} {act : CheckM α}
    {act' : CheckM α'} {k : α → CheckM β} {k' : α' → CheckM β'} {s lowered : State} (h : Relates R act act' s lowered)
    (next : ∀ a a', R a a' → Relates S (k a) (k' a') s lowered) : Relates S (act >>= k) (act' >>= k') s lowered := by
  obtain ⟨a,a',ha,ha',r⟩ := h
  obtain ⟨b,b',hb,hb',r'⟩ := next a a' r
  exact ⟨b,b',by rw [bind_value ha]; exact hb,by rw [bind_value ha']; exact hb',r'⟩

theorem Agrees.relates {α : Type} {act : CheckM α} {s lowered : State} (h : Agrees act s lowered) :
    Relates Eq act act s lowered := by
  obtain ⟨a,hs,ho⟩ := h
  exact ⟨a,a,hs,ho,rfl⟩

/-- Checks that each leave their state as it was and never fail track each
other in two states of the same shape. -/
theorem Relates.tracks {α β : Type} {R : α → β → Prop} {act : CheckM α} {act' : CheckM β} {s lowered : State}
    (same : Same s lowered) (h : Relates R act act' s lowered) : Tracks R act act' s lowered := by
  obtain ⟨a,b,ha,hb,r⟩ := h
  refine ⟨fun x mid run => ?_,fun e run => ?_⟩
  · rw [ha] at run; cases run
    exact ⟨b,lowered,r,same,Frame.refl _,hb⟩
  · rw [ha] at run; cases run

/-- The located operand that a check gives, its places erased. -/
def locStrip (r : Option (List Place × Bool)) : Option (List Place × Bool) :=
  r.map fun x => (x.1.map stripPlace,x.2)

/-- Lists of places that are the same once erased. -/
def StripEq (l l' : List Place) : Prop := l.map stripPlace = l'.map stripPlace

theorem findVar_relates {s lowered : State} (same : Same s lowered) (x : Name) :
    Relates (fun v w => v.isSome = w.isSome) (findVar x) (findVar x) s lowered := by
  refine ⟨_,_,rfl,rfl,?_⟩
  simpa [visible] using congrArg Option.isSome (same.access x)

theorem passedMutable_wraps {q q' : Place} (h : stripPlace q = stripPlace q') :
    passedMutable q' = passedMutable q := by
  unfold passedMutable placeMutable
  rw [split_wraps h,← through_strip q',← h,through_strip]

theorem placeMutable_wraps {q q' : Place} (h : stripPlace q = stripPlace q') :
    placeMutable q' = placeMutable q := by
  unfold placeMutable
  rw [split_wraps h]

/-- A test of whether a place passes on a mutable reference that gives
the same answer at a place and at a wrapping of it, in two states of the
same shape. -/
def MutableWraps (mutableOf : Place → CheckM Bool) (s lowered : State) : Prop :=
  ∀ q q', stripPlace q = stripPlace q' → Relates Eq (mutableOf q) (mutableOf q') s lowered

theorem passedMutable_mutableWraps {s lowered : State} (same : Same s lowered) :
    MutableWraps passedMutable s lowered := fun q q' h => by
  rw [passedMutable_wraps h]; exact (passedMutable_agrees same q).relates

/-- The locations of a place and of a wrapping of it, and whether each
passes on a mutable reference, as `mutableOf` finds it. -/
theorem resolved_wraps {s lowered : State} (same : Same s lowered) {mutableOf : Place → CheckM Bool}
    (mo : MutableWraps mutableOf s lowered) {q q' : Place} (h : stripPlace q = stripPlace q')
    {β β' : Type} (R : β → β' → Prop) (k : List Place → Bool → β) (k' : List Place → Bool → β')
    (hk : ∀ l l' m, StripEq l l' → R (k l m) (k' l' m)) :
    Relates R (do let st ← get; let m ← mutableOf q; pure (k (resolvePlace st.vars q) m))
      (do let st ← get; let m ← mutableOf q'; pure (k' (resolvePlace st.vars q') m)) s lowered := by
  obtain ⟨b,b',hs,ho,eq⟩ := mo q q' h
  subst eq
  have getS : (get : CheckM State).run s = .ok (s,s) := rfl
  have getO : (get : CheckM State).run lowered = .ok (lowered,lowered) := rfl
  refine ⟨_,_,by rw [bind_value getS,bind_value hs]; rfl,by rw [bind_value getO,bind_value ho]; rfl,
    hk _ _ b (resolve_wraps same h).symm⟩

theorem locOfAs_withDropsOf (p : Program) (strict : Bool) (x : Expr) (pre early post : List Place)
    (mutableOf : Place → CheckM Bool) :
    locOfAs p strict (withDropsOf x pre early post) mutableOf = locOfAs p strict x mutableOf := by
  unfold withDropsOf; split
  · rfl
  · rw [locOfAs.eq_def]

theorem lateCall_withDropsOf (p : Program) (x : Expr) (pre early post : List Place) :
    lateCall p (withDropsOf x pre early post) = lateCall p x := by
  unfold withDropsOf; split
  · rfl
  · rw [lateCall.eq_def]

theorem methodProbe_wraps (p : Program) {q q' : Place} (h : stripPlace q = stripPlace q') (m : Name) (n : Nat) :
    (tryCatch (do pure (methodSig p (← placeTy p q') m n).toOption) fun _ => pure none : CheckM _) =
      tryCatch (do pure (methodSig p (← placeTy p q) m n).toOption) fun _ => pure none := by
  rw [placeTy_wraps p h]

mutual
/-- A wrapping is read late exactly where the operand it wraps is. -/
theorem lateCall_wraps {s lowered : State} (same : Same s lowered) (p : Program) :
    {e e' : Expr} → Wraps e e' → Relates Eq (lateCall p e) (lateCall p e') s lowered
  | _, _, .call (f := f) (args := args) (args' := args') ws => by
    rw [lateCall_withDropsOf]
    unfold lateCall
    split
    · exact Relates.ret s lowered rfl
    · refine (findVar_relates same f).bind fun v w hv => ?_
      by_cases sv : v.isSome = true
      · have sw : w.isSome = true := hv ▸ sv
        simp only [sv,sw,ite_true]; exact Relates.ret s lowered rfl
      · have sw : ¬w.isSome = true := hv ▸ sv
        simp only [sv,sw,Bool.false_eq_true,ite_false]
        split
        · exact lateArgs_wraps same p _ _ ws
        · exact Relates.ret s lowered rfl
  | _, _, .method (p := q) (q := q') (m := m) (args := args) (args' := args') w ws => by
    rw [lateCall_withDropsOf]
    unfold lateCall
    rw [methodProbe_wraps p w.strip,ws.length]
    refine (probe_agrees same p q (fun t => (methodSig p t m args.length).toOption)).relates.bind fun sig sig' eq => ?_
    subst eq
    split
    · exact lateArgs_wraps same p _ _ ws
    · exact Relates.ret s lowered rfl
  | _, _, .int _ | _, _, .bool _ | _, _, .str _ | _, _, .place _ | _, _, .transfer _ | _, _, .intList _
  | _, _, .temp _ => by unfold lateCall; exact Relates.ret s lowered rfl
  | _, _, .copy _ | _, _, .unary _ _ | _, _, .arith _ _ _ _ | _, _, .logic _ _ _ | _, _, .list _ _
  | _, _, .listInit _ => by rw [lateCall_withDropsOf]; unfold lateCall; exact Relates.ret s lowered rfl

theorem lateArgs_wraps {s lowered : State} (same : Same s lowered) (p : Program) (os : List Name) :
    (params : List Param) → {args args' : List Expr} → WrapsList args args' →
      Relates Eq (lateArgs p os params args) (lateArgs p os params args') s lowered
  | prm :: prms, _, _, .cons w ws => by
    unfold lateArgs
    refine (lateCall_wraps same p w).bind fun b b' eq => ?_
    subst eq
    split
    · exact Relates.ret s lowered rfl
    · exact lateArgs_wraps same p os prms ws
  | [], _, _, _ => by unfold lateArgs; exact Relates.ret s lowered rfl
  | _ :: _, _, _, .nil => by unfold lateArgs; exact Relates.ret s lowered rfl
end

/-- Located operands that are the same once their places are erased. -/
def LocRel (a b : Option (List Place × Bool)) : Prop := locStrip a = locStrip b

theorem LocRel.cases {a b : Option (List Place × Bool)} (h : LocRel a b) :
    (a = none ∧ b = none) ∨ ∃ l l' m, a = some (l,m) ∧ b = some (l',m) ∧ StripEq l l' := by
  rcases a with _ | ⟨l,m⟩ <;> rcases b with _ | ⟨l',m'⟩ <;> simp [LocRel,locStrip] at h
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨l,l',m,rfl,by rw [h.2],h.1⟩

theorem strip_append {l l' r r' : List Place} (h : StripEq l l') (hr : StripEq r r') : StripEq (l ++ r) (l' ++ r') := by
  simp only [StripEq,List.map_append] at *; rw [h,hr]

mutual
/-- A wrapping is a located operand exactly where the operand it wraps is,
with the same origins once erased. -/
theorem locOfAs_wraps {s lowered : State} (same : Same s lowered) (p : Program) (strict : Bool)
    {mutableOf : Place → CheckM Bool} (mo : MutableWraps mutableOf s lowered) :
    {e e' : Expr} → Wraps e e' → Relates LocRel (locOfAs p strict e mutableOf) (locOfAs p strict e' mutableOf) s lowered
  | _, _, .place w => by
    unfold locOfAs
    exact resolved_wraps same mo w.strip LocRel (fun l m => some (l,m)) (fun l m => some (l,m))
      fun l l' m h => by simp only [LocRel,locStrip,Option.map_some]; rw [h]
  | _, _, .call (f := f) (args := args) (args' := args') ws => by
    rw [locOfAs_withDropsOf]
    unfold locOfAs
    refine (findVar_relates same f).bind fun v w hv => ?_
    by_cases sv : v.isSome = true
    · have sw : w.isSome = true := hv ▸ sv
      simp only [sv,sw,ite_true]; exact Relates.ret s lowered rfl
    · have sw : ¬w.isSome = true := hv ▸ sv
      simp only [sv,sw,Bool.false_eq_true,ite_false]
      split
      · exact originsOf_wraps same p strict mo _ _ ws
      · exact Relates.ret s lowered rfl
  | _, _, .method (p := q) (q := q') (m := m) (args := args) (args' := args') w ws => by
    rw [locOfAs_withDropsOf]
    unfold locOfAs
    rw [methodProbe_wraps p w.strip,ws.length]
    refine (probe_agrees same p q (fun t => (methodSig p t m args.length).toOption)).relates.bind fun sig sig' eq => ?_
    subst eq
    split
    · rename_i self params _ os _
      refine (originsOf_wraps same p strict mo os params ws).bind fun r r' rel => ?_
      rcases rel.cases with ⟨rfl,rfl⟩ | ⟨rest,rest',mr,rfl,rfl,hr⟩
      · exact Relates.ret s lowered rfl
      · dsimp only
        split
        · rename_i recv
          split
          · exact resolved_wraps same mo w.strip LocRel (fun l b => some (l ++ rest,passOn recv.conv b && mr))
              (fun l b => some (l ++ rest',passOn recv.conv b && mr)) fun l l' b h => by
                simp only [LocRel,locStrip,Option.map_some]; rw [strip_append h hr]
          · exact Relates.ret s lowered (by simp only [LocRel,locStrip,Option.map_some]; rw [hr])
        · exact Relates.ret s lowered (by simp only [LocRel,locStrip,Option.map_some]; rw [hr])
    · exact Relates.ret s lowered rfl
  | _, _, .int _ | _, _, .bool _ | _, _, .str _ | _, _, .transfer _ | _, _, .intList _
  | _, _, .temp _ => by unfold locOfAs; exact Relates.ret s lowered rfl
  | _, _, .copy _ | _, _, .unary _ _ | _, _, .arith _ _ _ _ | _, _, .logic _ _ _ | _, _, .list _ _
  | _, _, .listInit _ => by rw [locOfAs_withDropsOf]; unfold locOfAs; exact Relates.ret s lowered rfl

theorem originsOf_wraps {s lowered : State} (same : Same s lowered) (p : Program) (strict : Bool)
    {mutableOf : Place → CheckM Bool} (mo : MutableWraps mutableOf s lowered) (os : List Name) :
    (params : List Param) → {args args' : List Expr} → WrapsList args args' →
      Relates LocRel (originsOf p strict os params args mutableOf) (originsOf p strict os params args' mutableOf)
        s lowered
  | prm :: prms, _, _, .cons w ws => by
    unfold originsOf
    refine (originsOf_wraps same p strict mo os prms ws).bind fun r r' rel => ?_
    rcases rel.cases with ⟨rfl,rfl⟩ | ⟨rest,rest',m,rfl,rfl,hr⟩
    · exact Relates.ret s lowered rfl
    · dsimp only
      split
      · refine (locOfAs_wraps same p strict mo w).bind fun l l' rl => ?_
        rcases rl.cases with ⟨rfl,rfl⟩ | ⟨qs,qs',mq,rfl,rfl,hq⟩
        · refine (lateCall_wraps same p w).bind fun b b' eq => ?_
          subst eq
          exact Relates.ret s lowered (by split <;> simp only [LocRel,locStrip,Option.map_some,Option.map_none] <;> rw [hr])
        · exact Relates.ret s lowered (by simp only [LocRel,locStrip,Option.map_some]; rw [strip_append hq hr])
      · exact Relates.ret s lowered (by simp only [LocRel,locStrip,Option.map_some]; rw [hr])
  | [], _, _, _ => by unfold originsOf; exact Relates.ret s lowered rfl
  | _ :: _, _, _, .nil => by unfold originsOf; exact Relates.ret s lowered rfl
end

theorem locOf_wraps {s lowered : State} (same : Same s lowered) (p : Program) {e e' : Expr} (w : Wraps e e') :
    Relates LocRel (locOf p e) (locOf p e') s lowered := by
  obtain ⟨a,b,ha,hb,r⟩ := locOfAs_wraps same p s.strictOrigins (passedMutable_mutableWraps same) w
  have getS : (get : CheckM State).run s = .ok (s,s) := rfl
  have getO : (get : CheckM State).run lowered = .ok (lowered,lowered) := rfl
  have strict : lowered.strictOrigins = s.strictOrigins := by rw [same.2]
  exact ⟨a,b,by unfold locOf; rw [bind_value getS]; exact ha,by unfold locOf; rw [bind_value getO,strict]; exact hb,r⟩

theorem locsOf_wraps {s lowered : State} (same : Same s lowered) (p : Program) {e e' : Expr} (w : Wraps e e') :
    Relates StripEq (locsOf p e) (locsOf p e') s lowered := by
  unfold locsOf
  refine (locOf_wraps same p w).bind fun a b r => Relates.ret s lowered ?_
  rcases r.cases with ⟨rfl,rfl⟩ | ⟨l,l',m,rfl,rfl,h⟩
  · rfl
  · exact h

theorem locsOf_withDropsOf (p : Program) (x : Expr) (pre early post : List Place) :
    locsOf p (withDropsOf x pre early post) = locsOf p x := by
  simp only [locsOf,locOf,locOfAs_withDropsOf]

theorem lateLocs_callOf (p : Program) (f : Name) (args : List Expr) (pre early post : List Place) :
    lateLocs p (withDropsOf (.call f args) pre early post) =
      if lateGetter p f then lateLocsList p args else locsOf p (.call f args) := by
  unfold withDropsOf; split
  · rw [lateLocs.eq_2]
  · rw [lateLocs.eq_3,← locsOf_withDropsOf p (.call f args) pre early post]
    unfold withDropsOf; rename_i h; simp only [h,Bool.false_eq_true,ite_false]

/-- An operand that is neither a place nor a call, wrapped or not, is read
late from its origins. -/
theorem lateLocs_plain (p : Program) {e : Expr} (np : ∀ q, e ≠ .place q) (nc : ∀ f a, e ≠ .call f a)
    (noDrops : ∀ f a pre early post, e ≠ .withDrops (.call f a) pre early post) : lateLocs p e = locsOf p e :=
  lateLocs.eq_4 p e (fun q h => np q h) (fun f a h => nc f a h) (fun f a pre early post h => noDrops f a pre early post h)

mutual
/-- A wrapping is read late from the places of the operand it wraps, erased. -/
theorem lateLocs_wraps {s lowered : State} (same : Same s lowered) (p : Program) {e e' : Expr} (w : Wraps e e') :
    Relates StripEq (lateLocs p e) (lateLocs p e') s lowered := by
  have plain : (∀ q, e ≠ .place q) → (∀ f a, e ≠ .call f a) → (∀ q, e' ≠ .place q) → (∀ f a, e' ≠ .call f a) →
      (∀ f a pre early post, e' ≠ .withDrops (.call f a) pre early post) →
      Relates StripEq (lateLocs p e) (lateLocs p e') s lowered := fun np nc np' nc' noDrops' => by
    rw [lateLocs_plain p np nc (fun f a => w.notDrops (.call f a)),lateLocs_plain p np' nc' noDrops']
    exact locsOf_wraps same p w
  cases w with
  | place w =>
    simp only [lateLocs]
    exact Relates.ret s lowered (by simp only [StripEq,List.map_cons,List.map_nil,w.strip])
  | call ws =>
    rename_i f args args' pre early post
    rw [lateLocs_callOf,lateLocs.eq_2]
    by_cases late : lateGetter p f = true
    · simp only [late,ite_true]; exact lateLocsList_wraps same p ws
    · simp only [late,Bool.false_eq_true,ite_false]
      have w0 := Wraps.call (pre := []) (early := []) (post := []) (f := f) ws
      rw [withDropsOf_nil] at w0
      exact locsOf_wraps same p w0
  | _ =>
    apply plain <;> intros <;> intro h <;>
      first | cases h | (unfold withDropsOf at h; split at h <;> cases h)

theorem lateLocsList_wraps {s lowered : State} (same : Same s lowered) (p : Program) :
    {es es' : List Expr} → WrapsList es es' → Relates StripEq (lateLocsList p es) (lateLocsList p es') s lowered
  | _, _, .nil => by simp only [lateLocsList]; exact Relates.ret s lowered rfl
  | _, _, .cons w ws => by
    simp only [lateLocsList]
    exact (lateLocs_wraps same p w).bind fun l l' hl => (lateLocsList_wraps same p ws).bind fun r r' hr =>
      Relates.ret s lowered (strip_append hl hr)
end

end MojoGrimoire.Check.TypeCleanup
