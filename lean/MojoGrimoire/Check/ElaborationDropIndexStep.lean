import MojoGrimoire.Check.ArgCases
import MojoGrimoire.Check.ElaborationDropIndexFit
import MojoGrimoire.Check.ElaborationDropIndexLists

/-!
The step of `TypeCleanup.DropBelow` for the index of a subscript
(`checkIndex`). An index of a place that is not a list or an array is
checked as an `Int` value, and the wrapped index is too: the wrapping, or
the wrapping in the index's second wrapper, whose releases keep the shape
(`tracks_released`). An index of a list or an array goes to `checkArg`
when it is a place, a list literal or a string, and to `resultCopyLast`
otherwise. A wrapping takes the same arm, but for a list literal under its
own wrapper or under the second wrapper, which takes `resultCopyLast`:
a literal whose type is not `Int` fits neither, and a literal of `Int`s is
checked by both as the same value (`intArg_same`). The second wrapper is
never around a place or a string, which make no hidden cell
(`IndexHeld`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem Tracks.ofSame {α β : Type} {R : α → β → Prop} {a b : CheckM α} {c : CheckM β} {s lowered : State}
    (hs : SameSuccess a b) (h : Tracks R b c s lowered) : Tracks R a c s lowered := by
  refine ⟨fun x mid run => h.1 x mid (SameSuccess.ok hs run),fun e run => ?_⟩
  cases hb : b.run s with
  | error e' => exact h.2 e' hb
  | ok v =>
    have eq := hs s
    rw [run,hb] at eq
    cases eq

/-- A check followed by the misfit of its type is tracked by the check of
`resultCopyLast` when the check as a value is. -/
theorem tracks_toCopyLast {A : CheckM Ty} (e : Expr) (fit : Fit) (t : Ty) {check : Bool → CheckM Ty}
    (retry : CheckM Bool) {s lowered : State} (h : Tracks Eq A (check false) s lowered) :
    Tracks Eq (do let u ← A; expectArg fit t u) (resultCopyLast e fit t check retry) s lowered := by
  refine ⟨fun a mid run => ?_,fun err run => ?_⟩
  · obtain ⟨t0,m1,ha,rest⟩ := bind_success run
    obtain ⟨_,o1,eq,same,frame,low⟩ := h.1 t0 m1 ha
    subst eq
    obtain ⟨_,o2,_,same2,frame2,low2⟩ := (tracks_expectArg same fit t t0).1 a mid rest
    exact ⟨(),o2,rfl,same2,frame.trans frame2,by rw [copyLast_ok e fit t check retry low]; exact low2⟩
  · cases ha : A.run s with
    | error e0 =>
      obtain ⟨_,low⟩ := h.2 e0 ha
      exact copyLast_fails e fit t check retry low
    | ok pair =>
      rw [bind_value ha] at run
      obtain ⟨_,o1,eq,same,_,low⟩ := h.1 pair.1 pair.2 ha
      subst eq
      obtain ⟨e1,low2⟩ := (tracks_expectArg same fit t pair.1).2 err run
      exact ⟨e1,by rw [copyLast_ok e fit t check retry low]; exact low2⟩

theorem same_tail (x : CheckM Unit) (tail : CheckM Unit) (ht : ∀ s, tail.run s = .ok ((),s)) :
    SameSuccess (x >>= fun _ => tail) x := by
  intro s
  cases hx : x.run s with
  | error e => rw [StateT.run_bind,hx]; rfl
  | ok pair => rw [bind_value hx,ht]

/-- A deferred literal argument has the successes of its match. -/
theorem deferList?_success {α : Type} (retry : Bool) (rest : Option (CheckError → CheckM Unit))
    (typing : CheckM Unit) (x : CheckM α) : SameSuccess (deferList? retry rest typing x) x := by
  intro s
  cases hx : x.run s with
  | ok v => rw [((deferList?_agrees retry rest typing x) s v).mpr hx]
  | error e =>
    cases hd : (deferList? retry rest typing x).run s with
    | ok v => rw [((deferList?_agrees retry rest typing x) s v).mp hd] at hx; cases hx
    | error _ => rfl

/-- A literal of `Int`s as the index of a list or an array is checked as an
argument as it is checked as an `Int` value. -/
theorem intArg_same (p : Program) (es : List Expr) :
    SameSuccess (checkArg p (.overload "__getitem__") "__getitem__" ⟨.read,"idx",.int⟩ .value (.list .int es) >>=
        fun _ => Pure.pure ())
      (checkExprAs p false (.list .int es) false none false >>= fun u => expectArg (.overload "__getitem__") .int u) := by
  have tail : ∀ (e : Expr) (f : Nat → List Place → CheckM Unit), (∀ k l s, (f k l).run s = .ok ((),s)) →
      ∀ s, (mark >>= fun k => nestedLocs p e >>= fun l => f k l).run s = .ok ((),s) := by
    intro e f hf s
    obtain ⟨r,hr,_⟩ := nestedLocs_agrees p s e
    rw [bind_value (show (mark : CheckM Nat).run s = .ok (s.changes.length,s) from rfl),bind_value hr,hf]
  rw [checkArg.eq_def]
  dsimp only
  refine fun s => ((SameSuccess.bind (deferList?_success _ _ _ _) fun _ => SameSuccess.refl _) s).trans ?_
  revert s
  simp only [show rejectTypeName p Ty.int = pure () from rfl,passValue_read,pure_bind,ArgLoad.borrowedBy,
    ArgLoad.retains,Bool.not_true,beq_self_eq_true,Bool.true_and,Bool.not_false,Bool.or_false,ite_true,
    show (Ty.int == Ty.unknown) = false from rfl,Bool.false_and,Bool.false_eq_true,ite_false]
  by_cases len : es.length = 1
  · obtain ⟨a,rfl⟩ : ∃ a, es = [a] := by
      match es,len with
      | [a],_ => exact ⟨a,rfl⟩
    simp only [List.length_singleton,bne_self_eq_false,Bool.false_eq_true,ite_false,bind_assoc]
    exact SameSuccess.bind (SameSuccess.refl _) fun t => same_tail _ _ (tail _ _ fun _ _ _ => rfl)
  · have ne : (es.length != 1) = true := by simpa using len
    rw [checkExprAs.eq_18 _ _ _ _ _ _ (fun e eq => len (by rw [eq]; rfl))]
    simp only [ne,ite_true,bind_assoc,pure_bind]
    exact SameSuccess.bind (intElems_fits p _ es _ _) fun _ => same_tail _ _ (tail _ _ fun _ _ _ => rfl)

/-- An index that the check of a subscript passes as an argument: a place,
a list literal or a string. -/
def ArgForm (e : Expr) : Prop := (∃ q, e = .place q) ∨ (∃ t es, e = .list t es) ∨ (∃ v, e = .str v)

theorem checkIndex_arg (p : Program) (base : Option Ty) (i : Expr) (a : ArgForm i) :
    checkIndex p base i = (if base.any (overloaded · "__getitem__") then
        copyLastIfList base (do let _ ← checkArg p (.overload "__getitem__") "__getitem__" ⟨.read,"idx",.int⟩ .value i)
      else (do let t ← checkExprAs p false i; expect .int t)) := by
  rcases a with ⟨q,rfl⟩ | ⟨t,es,rfl⟩ | ⟨v,rfl⟩
  · rw [checkIndex.eq_1]; simp only [ite_true]
  · rw [checkIndex.eq_2]; simp only [ite_true]
  · rw [checkIndex.eq_3]; simp only [ite_true]

theorem checkIndex_val (p : Program) (base : Option Ty) (i : Expr) (a : ¬ArgForm i) :
    checkIndex p base i = (if base.any (overloaded · "__getitem__") then
        resultCopyLast i (.overload "__getitem__") .int (fun x => checkExprAs p x i) (returnsRef p i)
      else (do let t ← checkExprAs p false i; expect .int t)) := by
  rw [checkIndex.eq_4 _ _ _ (fun q eq => a (.inl ⟨q,eq⟩)) (fun t es eq => a (.inr (.inl ⟨t,es,eq⟩)))
    (fun v eq => a (.inr (.inr ⟨v,eq⟩)))]
  simp only [Bool.false_eq_true,ite_false]

theorem argForm_wraps {i j : Expr} (w : Wraps i j) (a : ArgForm j) : ArgForm i := by
  cases w <;> first
    | exact .inl ⟨_,rfl⟩
    | exact .inr (.inl ⟨_,_,rfl⟩)
    | exact .inr (.inr ⟨_,rfl⟩)
    | (unfold withDropsOf at a; split at a <;> (rcases a with ⟨_,eq⟩ | ⟨_,_,eq⟩ | ⟨_,eq⟩ <;> cases eq))
    | (rcases a with ⟨_,eq⟩ | ⟨_,_,eq⟩ | ⟨_,eq⟩ <;> cases eq)

/-- The check of an index as an `Int` value, under its own releases or the
index's second wrapper. -/
theorem tracks_indexValue (p : Program) {i j : Expr} (wi : WrapsInner i j) {s lowered : State}
    (st : Start p s lowered (releasesIn j)) {n : Nat} (h : DropBelow p n) (lt : 5 * sizeOf i < n) :
    Tracks Eq (checkExprAs p false i) (checkExprAs p false j) s lowered := by
  cases wi with
  | plain w => exact h.expr false i j false none false s lowered lt w st
  | after due w =>
    rename_i e'
    apply tracks_released p false e' due (st.sub fun q m => by simp [releasesIn,m])
    exact h.expr false i e' false none false s lowered lt w (st.sub fun q m => by simp [releasesIn,m])
  | placeDrops pre w =>
    rename_i a b
    by_cases hp : pre.isEmpty = true
    · have hp' : pre = [] := List.isEmpty_iff.mp hp
      subst hp'
      rw [inner_empty]
      apply tracks_wrapped p false false none false (.place a) (.place b) [] [] []
        (by intro op x y eq; cases eq) rfl (prePlain_place _ _)
      · exact st.sub fun q m => by cases m
      · intro l sa
        have e1 : checkExprAs p false (.place a) = checkExprAs p false (.place a) l none sa := by
          rw [checkExprAs.eq_4, checkExprAs.eq_4]
        rw [e1]
        exact h.expr false (.place a) (.place b) l none sa s lowered (by simpa using lt) (.place w)
          (st.sub fun q m => by simpa [releasesIn] using m)
    · have hne : pre.isEmpty = false := by rw [List.isEmpty_eq_false_iff]; simpa using hp
      rw [← withDropsOf_nonempty (e := .place b) hne]
      apply tracks_wrapped p false false none false (.place a) (.place b) pre [] []
        (by intro op x y eq; cases eq) rfl (prePlain_place _ _)
      · exact st.sub fun q m => by
          have m' : q ∈ pre := by simpa using m
          simp only [releasesIn, List.append_nil, List.mem_append]
          exact Or.inl m'
      · intro l sa
        have e1 : checkExprAs p false (.place a) = checkExprAs p false (.place a) l none sa := by
          rw [checkExprAs.eq_4, checkExprAs.eq_4]
        rw [e1]
        exact h.expr false (.place a) (.place b) l none sa s lowered (by simpa using lt) (.place w)
          (st.sub fun q m => by
            have m' : q ∈ releasesIn (Expr.place b) := by simpa [releasesIn] using m
            simp only [releasesIn, List.append_nil, List.mem_append]
            exact Or.inr m')

/-- A list literal whose type is not `Int`, wrapped, fails as the index of
a list or an array: its check gives no `Int`. -/
theorem copyLast_listFails (p : Program) {j : Expr}
    (form : ∀ T m s, (checkExprAs p false j false none false).run s = .ok (T,m) → T ≠ .int) (s : State) :
    ∃ e, (resultCopyLast j (.overload "__getitem__") .int (fun x => checkExprAs p x j) (returnsRef p j)).run s =
      .error e := by
  cases hc : (checkExprAs p false j false none false).run s with
  | error e0 => exact copyLast_fails j _ _ (fun x => checkExprAs p x j) _ hc
  | ok pair =>
    rw [copyLast_ok j _ _ (fun x => checkExprAs p x j) _ hc]
    have hb : (Ty.int == pair.1) = false := beq_eq_false_iff_ne.mpr fun e => form pair.1 pair.2 s hc e.symm
    unfold expectArg
    simp only [hb,Bool.false_eq_true,ite_false]
    exact ⟨_,rfl⟩

/-- A list literal whose type is not `Int`, as the index of a list or an
array, against a wrapping that is checked as a value and gives no `Int`:
neither is accepted. -/
theorem tracks_listMisfit (p : Program) {t : Ty} (es : List Expr) (ht : t ≠ .int) {j : Expr}
    (form : ∀ T m s, (checkExprAs p false j false none false).run s = .ok (T,m) → T ≠ .int) (s lowered : State) :
    Tracks Eq (checkArg p (.overload "__getitem__") "__getitem__" ⟨.read,"idx",.int⟩ .value (.list t es) >>=
        fun _ => Pure.pure ())
      (resultCopyLast j (.overload "__getitem__") .int (fun x => checkExprAs p x j) (returnsRef p j)) s lowered := by
  refine ⟨fun a mid run => ?_,fun _ _ => copyLast_listFails p form lowered⟩
  obtain ⟨_,_,arg,_⟩ := bind_success run
  exact absurd arg (arg_notInt p es ht)

/-- A wrapping of a list literal whose type is not `Int` gives no `Int`,
also in the second wrapper of an index. -/
theorem listWraps_notInt (p : Program) {t : Ty} {es : List Expr} {j : Expr} (ht : t ≠ .int)
    (wi : WrapsInner (.list t es) j) : ∀ T m s, (checkExprAs p false j false none false).run s = .ok (T,m) →
      T ≠ .int := by
  have inner : ∀ {e'}, Wraps (.list t es) e' → ∀ T m s, (checkExprAs p false e' false none false).run s =
      .ok (T,m) → T ≠ .int := by
    intro e' w T m s run
    cases w with
    | intList _ => exact absurd rfl ht
    | list _ _ => exact wrapped_notInt p _ _ _ _ ht run
  intro T m s run
  cases wi with
  | plain w => exact inner w T m s run
  | after due w =>
    rw [released_eq] at run
    obtain ⟨T0,_,ran,ends⟩ := bind_success run
    rw [endDrops_ok p _ _ _ ends]
    exact inner w T0 _ s ran

/-- A place read as the index of a list or an array, released with its last
uses: the argument check tracks the value check and the `Int` fit, since a
place of `Int` copies implicitly and another type fails both. -/
theorem tracks_placeArg (p : Program) (n : Nat) (h : DropBelow p n) (a b : Place) (w : WrapsPlace a b)
    (pre : List Place) {s lowered : State} (st : Start p s lowered (pre ++ releasesPlace b))
    (lt : 5 * sizeOf a + 8 < n) :
    Tracks Eq
      (checkArg p (.overload "__getitem__") "__getitem__" ⟨.read, "idx", .int⟩ .value (.place a) >>=
        fun _ => Pure.pure ())
      (resultCopyLast (.withDrops (.place b) pre [] []) (.overload "__getitem__") .int
        (fun x => checkExprAs p x (.withDrops (.place b) pre [] []))
        (returnsRef p (.withDrops (.place b) pre [] []))) s lowered := by
  have sz : sizeOf (Expr.place a) = 1 + sizeOf a := by simp
  have stq : Start p s lowered (releasesPlace b) := st.sub fun r m => by
    simp only [List.mem_append] at m ⊢
    exact .inr m
  have value : Tracks Eq (checkExprAs p false (.place a))
      (checkExprAs p false (.withDrops (.place b) pre [] [])) s lowered := by
    by_cases hp : pre.isEmpty = true
    · have hp' : pre = [] := List.isEmpty_iff.mp hp
      subst hp'
      rw [inner_empty]
      apply tracks_wrapped p false false none false (.place a) (.place b) [] [] []
        (by intro op x y eq; cases eq) rfl (prePlain_place _ _)
      · exact st.sub fun q m => by cases m
      · intro l sa
        have e1 : checkExprAs p false (.place a) = checkExprAs p false (.place a) l none sa := by
          rw [checkExprAs.eq_4, checkExprAs.eq_4]
        rw [e1]
        exact h.expr false (.place a) (.place b) l none sa s lowered (by omega) (.place w)
          (st.sub fun q m => by simpa [releasesIn] using m)
    · have hne : pre.isEmpty = false := by rw [List.isEmpty_eq_false_iff]; simpa using hp
      rw [← withDropsOf_nonempty (e := .place b) hne]
      apply tracks_wrapped p false false none false (.place a) (.place b) pre [] []
        (by intro op x y eq; cases eq) rfl (prePlain_place _ _)
      · exact st.sub fun q m => by
          have m' : q ∈ pre := by simpa using m
          simp only [List.mem_append]
          exact Or.inl m'
      · intro l sa
        have e1 : checkExprAs p false (.place a) = checkExprAs p false (.place a) l none sa := by
          rw [checkExprAs.eq_4, checkExprAs.eq_4]
        rw [e1]
        exact h.expr false (.place a) (.place b) l none sa s lowered (by omega) (.place w)
          (st.sub fun q m => by
            have m' : q ∈ releasesIn (Expr.place b) := by simpa [releasesIn] using m
            simp only [List.mem_append]
            exact Or.inr m')
  have src : (checkArg p (.overload "__getitem__") "__getitem__" ⟨.read, "idx", .int⟩ .value (.place a) >>=
        fun _ => Pure.pure ()) =
      (checkIndices p a >>= fun _ => readPlace p a >>= fun t =>
        expectArg (.overload "__getitem__") .int t) := by
    rw [MojoGrimoire.Check.checkArg_place]
    have hc : (Conv.read == Conv.mutable || Conv.read == Conv.ref) = false := rfl
    rw [hc]
    simp only [Bool.false_eq_true, ite_false, pure_bind, MojoGrimoire.Check.passPlace_read, bind_assoc]
    have hm : (mark >>= fun _ => (Pure.pure () : CheckM Unit)) = pure () := by
      funext st; rfl
    rw [hm]
    simp only [bind_unit_pure]
  have hsame : SameSuccess
      (checkIndices p a >>= fun _ => readPlace p a >>= fun t =>
        expectArg (.overload "__getitem__") .int t)
      (checkExprAs p false (.place a) >>= fun u => expectArg (.overload "__getitem__") .int u) := by
    have exp : checkExprAs p false (.place a) = (checkIndices p a >>= fun _ => copyPlace p a) := by
      rw [checkExprAs.eq_4]; rfl
    rw [exp]
    simp only [bind_assoc]
    refine SameSuccess.bind (SameSuccess.refl _) fun _ => ?_
    have cp : copyPlace p a = (readPlace p a >>= fun t => requireImplicitCopy p t >>= fun _ => pure t) := rfl
    rw [cp]
    simp only [bind_assoc]
    refine SameSuccess.bind (SameSuccess.refl _) fun t => ?_
    simp only [pure_bind]
    exact sameSuccess_copyFit p _ t
  rw [src]
  refine Tracks.ofSame hsame ?_
  refine tracks_toCopyLast (e := .withDrops (.place b) pre [] []) (fit := .overload "__getitem__")
    (t := .int) (check := fun x => checkExprAs p x (.withDrops (.place b) pre [] []))
    (retry := returnsRef p (.withDrops (.place b) pre [] [])) ?_
  exact tracks_indexValue p (.placeDrops pre w)
    (st.sub fun r m => by simpa [releasesIn] using m) h (by omega)

theorem checkIndex_step (p : Program) (base : Option Ty) (i j : Expr) (wi : WrapsInner i j) (held : IndexHeld i j)
    {s lowered : State} (st : Start p s lowered (releasesIn j)) (h : DropBelow p (5 * sizeOf i + 4)) :
    Tracks Eq (checkIndex p base i) (checkIndex p base j) s lowered := by
  have value := tracks_indexValue p wi st h (by omega)
  have plainValue : Tracks Eq (do let t ← checkExprAs p false i; expect .int t)
      (do let t ← checkExprAs p false j; expect .int t) s lowered :=
    value.bind fun t t' _ _ eq same _ _ => by subst eq; exact tracks_expect same _ _
  by_cases ai : ArgForm i <;> by_cases aj : ArgForm j
  · rw [checkIndex_arg p base i ai,checkIndex_arg p base j aj]
    refine Tracks.ite _ (fun _ => ?_) (fun _ => plainValue)
    have harg : Tracks Eq
        (do let _ ← checkArg p (.overload "__getitem__") "__getitem__" ⟨.read,"idx",.int⟩ .value i
            Pure.pure ())
        (do let _ ← checkArg p (.overload "__getitem__") "__getitem__" ⟨.read,"idx",.int⟩ .value j
            Pure.pure ()) s lowered := by
      cases wi with
      | plain w => exact (h.checkArg _ _ _ _ i j _ _ (by omega) w st).discard
      | after due w => rcases aj with ⟨_,eq⟩ | ⟨_,_,eq⟩ | ⟨_,eq⟩ <;> cases eq
      | placeDrops pre w => rcases aj with ⟨_,eq⟩ | ⟨_,_,eq⟩ | ⟨_,eq⟩ <;> cases eq
    exact harg.copyLastIfListBoth
  · rw [checkIndex_arg p base i ai,checkIndex_val p base j aj]
    refine Tracks.ite _ (fun _ => ?_) (fun _ => plainValue)
    rcases ai with ⟨q,hq⟩ | ⟨t,es,rfl⟩ | ⟨v,rfl⟩
    · subst hq
      cases wi with
      | plain w => cases w; exact absurd (.inl ⟨_,rfl⟩) aj
      | after due w => exact absurd (held _ due rfl) (by simp [tempsIn])
      | placeDrops pre w =>
        exact Tracks.copyLastIfListLeft (base := base) (tracks_placeArg p _ h q _ w pre
          (st.sub fun r m => by simpa only [releasesIn, List.append_nil] using m)
          (by rw [Expr.place.sizeOf_spec]; omega))
    · by_cases ht : t = .int
      · subst ht
        exact Tracks.copyLastIfListLeft (base := base) (Tracks.ofSame (intArg_same p es)
          (tracks_toCopyLast j (.overload "__getitem__") .int (returnsRef p j) value))
      · exact Tracks.copyLastIfListLeft (base := base)
          (tracks_listMisfit p es ht (listWraps_notInt p ht wi) _ _)
    · cases wi with
      | plain w => cases w; exact absurd (.inr (.inr ⟨v,rfl⟩)) aj
      | after due w => exact absurd (held _ due rfl) (by simp [tempsIn])
  · rw [checkIndex_val p base i ai,checkIndex_arg p base j aj]
    cases wi with
    | plain w => exact absurd (argForm_wraps w aj) ai
    | after due w => rcases aj with ⟨_,eq⟩ | ⟨_,_,eq⟩ | ⟨_,eq⟩ <;> cases eq
    | placeDrops pre w => exact absurd (.inl ⟨_,rfl⟩) ai
  · rw [checkIndex_val p base i ai,checkIndex_val p base j aj]
    exact Tracks.ite _ (fun _ => tracks_resultCopyLast _ _ _ _ value) (fun _ => plainValue)

end MojoGrimoire.Check.TypeCleanup
