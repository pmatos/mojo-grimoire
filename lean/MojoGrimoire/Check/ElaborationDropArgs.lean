import MojoGrimoire.Check.ArgOrderFacts
import MojoGrimoire.Check.ElaborationDropArgWraps

/-!
The steps of `TypeCleanup.DropBelow` for the typing of operands: the
typing of an operand (`typeArg`), of a list of them (`typeArgs`), and of
the own expressions of a call's arguments (`ownArgs`). Each types an
operand without the releases that elaboration puts around it, so the
wrapping of an operation is typed as the operation with its operands
wrapped (`typeArg_withDropsOf`, `ownArgs_withDropsOf`), and a wrapping
holds a string or a call of `range` exactly where the source does
(`holds_wraps`). The step for the arguments of a call (`checkArgs`)
follows from the step for each argument.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem withDropsOf_nil (e : Expr) : withDropsOf e [] [] [] = e := by simp [withDropsOf]

theorem holds_withDropsOf (p : Program) (e : Expr) (pre early post : List Place) :
    holdsStrOrRange p (withDropsOf e pre early post) = holdsStrOrRange p e := by
  unfold withDropsOf; split
  · rfl
  · simp only [holdsStrOrRange]

mutual
/-- A wrapping holds a string or a call of `range` exactly where the
expression it wraps does. -/
theorem holds_wraps (p : Program) : {e e' : Expr} → Wraps e e' → holdsStrOrRange p e' = holdsStrOrRange p e
  | _, _, .int _ | _, _, .bool _ | _, _, .str _ | _, _, .place _ | _, _, .transfer _ | _, _, .temp _ => rfl
  | _, _, .copy _ | _, _, .method _ _ | _, _, .listInit _ | _, _, .call _ | _, _, .callValue _ _ => by
    rw [holds_withDropsOf]; rfl
  | _, _, .funRef _ => rfl
  | _, _, .unary w _ => by rw [holds_withDropsOf]; simp only [holdsStrOrRange,holds_wraps p w]
  | _, _, .arith _ a b _ => by rw [holds_withDropsOf]; simp only [holdsStrOrRange,holds_wraps p a,holds_wraps p b]
  | _, _, .logic _ a b => by rw [holds_withDropsOf]; simp only [holdsStrOrRange,holds_wraps p a,holds_inner p b]
  | _, _, .intList ws => by simp only [holdsStrOrRange,holdsList_wraps p ws]
  | _, _, .list _ ws => by rw [holds_withDropsOf]; simp only [holdsStrOrRange,holdsList_wraps p ws]

theorem holds_inner (p : Program) : {e e' : Expr} → WrapsInner e e' → holdsStrOrRange p e' = holdsStrOrRange p e
  | _, _, .plain w => holds_wraps p w
  | _, _, .after _ w => by simp only [holdsStrOrRange,holds_wraps p w]
  | _, _, .placeDrops _ w => by simp only [holdsStrOrRange]

theorem holdsList_wraps (p : Program) : {es es' : List Expr} → WrapsList es es' →
    holdsStrOrRangeList p es' = holdsStrOrRangeList p es
  | _, _, .nil => rfl
  | _, _, .cons w ws => by simp only [holdsStrOrRangeList,holds_wraps p w,holdsList_wraps p ws]
end

theorem typeArg_drops (p : Program) (e : Expr) (pre early post : List Place) :
    typeArg p (.withDrops e pre early post) = typeArg p e := by
  rw [typeArg.eq_def]

theorem typeArg_withDropsOf (p : Program) (e : Expr) (pre early post : List Place) :
    typeArg p (withDropsOf e pre early post) = typeArg p e := by
  unfold withDropsOf; split
  · rfl
  · exact typeArg_drops p e pre early post

theorem ownArgs_drops (p : Program) (e : Expr) (pre early post : List Place) (rest : List Expr) :
    ownArgs p (.withDrops e pre early post :: rest) = ownArgs p (e :: rest) := by
  rw [ownArgs.eq_def]

theorem ownArgs_withDropsOf (p : Program) (e : Expr) (pre early post : List Place) (rest : List Expr) :
    ownArgs p (withDropsOf e pre early post :: rest) = ownArgs p (e :: rest) := by
  unfold withDropsOf; split
  · rfl
  · exact ownArgs_drops p e pre early post rest

theorem drops_sub {x : Expr} {pre early post : List Place} {q : Place} (m : q ∈ releasesIn x) :
    q ∈ releasesIn (withDropsOf x pre early post) := by
  rw [releases_withDropsOf]; exact List.mem_append_right _ m

theorem Start.dropsOf {p : Program} {s lowered : State} {x : Expr} {pre early post : List Place}
    (st : Start p s lowered (releasesIn (withDropsOf x pre early post))) : Start p s lowered (releasesIn x) :=
  st.sub fun _ m => drops_sub m

/-- A typing that ends in no type is tracked once its own checks are. -/
theorem Tracks.unknown {α β : Type} {R : α → β → Prop} {act : CheckM α} {act' : CheckM β} {s lowered : State}
    (h : Tracks R act act' s lowered) :
    Tracks Eq (do let _ ← act; Pure.pure Ty.unknown) (do let _ ← act'; Pure.pure Ty.unknown) s lowered :=
  h.bind fun _ _ _ _ _ same _ _ => Tracks.pure same rfl

/-- The typing of a right operand of `and` or `or`, also in its second
wrapper. -/
theorem typeArg_inner (p : Program) {b b' : Expr} (w : WrapsInner b b') {s lowered : State}
    (st : Start p s lowered (releasesIn b')) {n : Nat} (h : DropBelow p n) (lt : 5 * sizeOf b + 1 < n) :
    Tracks Eq (typeArg p b) (typeArg p b') s lowered := by
  cases w with
  | plain w => exact h.typeArg b b' s lowered lt w st
  | after due w =>
    rw [typeArg_drops,typeArg_drops]
    exact h.typeArg _ _ s lowered lt w (st.sub fun q m => by simp [releasesIn,m])
  | placeDrops pre w =>
    rw [typeArg_drops]
    simp only [typeArg,holdsStrOrRange,Bool.false_eq_true,ite_false]
    refine (h.typePlace _ _ s lowered (by drop_bound) w (st.sub fun q m => by
      simp only [releasesIn,List.mem_append] at m ⊢; exact .inr m)).bind fun _ _ mid out _ same _ _ => ?_
    exact tracks_placeTy p same w.strip

/-- The typing of an operand is tracked by the typing of its wrapping. -/
theorem typeArg_step (p : Program) (e e' : Expr) (w : Wraps e e') {s lowered : State}
    (st : Start p s lowered (releasesIn e')) (h : DropBelow p (5 * sizeOf e + 1)) :
    Tracks Eq (typeArg p e) (typeArg p e') s lowered := by
  have expr : ∀ x, Wraps e x → (∀ q ∈ releasesIn x, q ∈ releasesIn e') →
      Tracks Eq (checkExprAs p (callForm e) e) (checkExprAs p (callForm e) x) s lowered :=
    fun x wx sub => h.expr _ e x false none false s lowered (by omega) wx (st.sub sub)
  cases w with
  | int k => simp only [typeArg,holdsStrOrRange,Bool.false_eq_true,ite_false]; exact expr _ (.int k) fun _ m => m
  | bool b => simp only [typeArg,holdsStrOrRange,Bool.false_eq_true,ite_false]; exact expr _ (.bool b) fun _ m => m
  | str t => simp only [typeArg,holdsStrOrRange,ite_true]; exact Tracks.pure st.same rfl
  | place w =>
    rename_i q q'
    simp only [typeArg,holdsStrOrRange,Bool.false_eq_true,ite_false]
    refine (h.typePlace q q' s lowered (by drop_bound) w st).bind fun _ _ mid out _ same _ _ => ?_
    exact tracks_placeTy p same w.strip
  | transfer w =>
    simp only [typeArg,holdsStrOrRange,Bool.false_eq_true,ite_false]
    exact expr _ (.transfer w) fun _ m => m
  | copy w =>
    rw [typeArg_withDropsOf]
    simp only [typeArg,holdsStrOrRange,Bool.false_eq_true,ite_false]
    exact expr _ (by simpa only [withDropsOf_nil] using Wraps.copy (pre := []) (early := []) (post := []) w)
      fun _ m => drops_sub m
  | call ws =>
    rename_i f args args' pre early post
    rw [typeArg_withDropsOf]
    simp only [typeArg,holdsStrOrRange]
    apply Tracks.ite
    · intro _
      exact (h.typeArgs args args' s lowered (by drop_bound) ws (st.dropsOf.sub fun _ m => m)).unknown
    · intro _
      exact expr _ (by simpa only [withDropsOf_nil] using Wraps.call (pre := []) (early := []) (post := []) (f := f) ws)
        fun _ m => drops_sub m
  | method w ws =>
    rw [typeArg_withDropsOf]
    simp only [typeArg,holdsStrOrRange,Bool.false_eq_true,ite_false]
    exact expr _ (by simpa only [withDropsOf_nil] using Wraps.method (pre := []) (early := []) (post := []) w ws)
      fun _ m => drops_sub m
  | unary w c =>
    rename_i op a a' pre early post
    rw [typeArg_withDropsOf]
    simp only [typeArg,holdsStrOrRange,holds_wraps p w]
    apply Tracks.ite
    · intro _
      exact (h.typeArg a a' s lowered (by drop_bound) w (st.dropsOf.sub fun _ m => by simpa [releasesIn] using m)).unknown
    · intro _
      have w0 := Wraps.unary (pre := []) (early := []) (post := []) (op := op) w (.inr rfl)
      rw [withDropsOf_nil] at w0
      exact expr _ w0 fun _ m => drops_sub m
  | arith l wa wb c =>
    rename_i op a a' b b' pre early post
    rw [typeArg_withDropsOf]
    simp only [typeArg,holdsStrOrRange,holds_wraps p wa,holds_wraps p wb]
    apply Tracks.ite
    · intro _
      refine (h.typeArg a a' s lowered (by drop_bound) wa
        (st.dropsOf.sub fun _ m => by simp [releasesIn,m])).bind fun _ _ mid out _ same frame _ => ?_
      exact (h.typeArg b b' mid out (by drop_bound) wb
        (st.dropsOf.next same frame fun _ m => by simp [releasesIn,m])).unknown
    · intro _
      have w0 := Wraps.arith (pre := []) (early := []) (post := []) l wa wb (.inr rfl)
      rw [withDropsOf_nil] at w0
      exact expr _ w0 fun _ m => drops_sub m
  | logic l wa wb =>
    rename_i op a a' b b' pre post
    rw [typeArg_withDropsOf]
    simp only [typeArg,holdsStrOrRange,holds_wraps p wa,holds_inner p wb]
    apply Tracks.ite
    · intro _
      refine (h.typeArg a a' s lowered (by drop_bound) wa
        (st.dropsOf.sub fun _ m => by simp [releasesIn,m])).bind fun _ _ mid out _ same frame _ => ?_
      exact (typeArg_inner p wb (st.dropsOf.next same frame fun _ m => by simp [releasesIn,m]) h
        (by drop_bound)).unknown
    · intro _
      have w0 := Wraps.logic (pre := []) (post := []) l wa wb
      rw [withDropsOf_nil] at w0
      exact expr _ w0 fun _ m => drops_sub m
  | intList ws =>
    rename_i es es'
    have st' : Start p s lowered (releasesList es') := st.sub fun _ m => by simpa [releasesIn] using m
    have elems := (h.typeArgs es es' s lowered (by drop_bound) ws st').unknown
    have whole := expr _ (.intList ws) fun _ m => m
    cases ws with
    | nil => simp only [typeArg,holdsStrOrRange,holdsStrOrRangeList]; exact elems
    | cons w rest =>
      cases rest with
      | nil =>
        simp only [typeArg,holdsStrOrRange,holdsStrOrRangeList,Bool.or_false,holds_wraps p w]
        exact Tracks.ite _ (fun _ => elems) (fun _ => whole)
      | cons w2 rest =>
        simp only [typeArg]
        rw [holds_wraps p (.intList (.cons w (.cons w2 rest)))]
        exact Tracks.ite _ (fun _ => elems) (fun _ => elems)
  | list nt ws =>
    rename_i t es es' pre early post
    rw [typeArg_withDropsOf]
    have elems := (h.typeArgs es es' s lowered (by drop_bound) ws (st.dropsOf.sub fun _ m => by
      simpa [releasesIn] using m)).unknown
    have w0 := Wraps.list (pre := []) (early := []) (post := []) nt ws
    rw [withDropsOf_nil] at w0
    have whole := expr _ w0 fun _ m => drops_sub m
    have holds : holdsStrOrRange p (.list t es') = holdsStrOrRange p (.list t es) := holds_wraps p w0
    cases t with
    | unknown => simp only [typeArg]; rw [holds]; exact Tracks.ite _ (fun _ => elems) (fun _ => elems)
    | int => simp at nt
    | _ => simp only [typeArg]; rw [holds]; exact Tracks.ite _ (fun _ => elems) (fun _ => whole)
  | listInit ws =>
    rw [typeArg_withDropsOf]
    simp only [typeArg,holdsStrOrRange,Bool.false_eq_true,ite_false]
    exact expr _ (by simpa only [withDropsOf_nil] using Wraps.listInit (pre := []) (early := []) (post := []) ws)
      fun _ m => drops_sub m
  | temp w =>
    simp only [typeArg,holdsStrOrRange,Bool.false_eq_true,ite_false]
    exact expr _ (.temp w) fun _ m => m
  | funRef f =>
    simp only [typeArg,holdsStrOrRange,Bool.false_eq_true,ite_false]
    exact expr _ (.funRef f) fun _ m => m
  | callValue wc ws =>
    rw [typeArg_withDropsOf]
    simp only [typeArg,holdsStrOrRange,Bool.false_eq_true,ite_false]
    exact expr _ (by simpa only [withDropsOf_nil] using
      Wraps.callValue (pre := []) (early := []) (post := []) wc ws) fun _ m => drops_sub m

theorem typeArgs_step (p : Program) (es es' : List Expr) (ws : WrapsList es es') {s lowered : State}
    (st : Start p s lowered (releasesList es')) (h : DropBelow p (5 * sizeOf es + 2)) :
    Tracks Eq (typeArgs p es) (typeArgs p es') s lowered := by
  cases ws with
  | nil => simp only [typeArgs]; exact Tracks.pure st.same rfl
  | cons w rest =>
    rename_i e e' es es'
    simp only [typeArgs]
    refine (h.typeArg e e' s lowered (by drop_bound) w (st.sub fun _ m => by simp [releasesList,m])).bind
      fun _ _ mid out _ same frame _ => ?_
    exact h.typeArgs es es' mid out (by drop_bound) rest (st.next same frame fun _ m => by simp [releasesList,m])

theorem Wraps.notDrops {e e' : Expr} (w : Wraps e e') (a : Expr) (pre early post : List Place) :
    e ≠ .withDrops a pre early post := by
  cases w <;> exact fun eq => by cases eq

/-- The own expression of an argument that is no literal, wrapped or not,
is typed as the argument. -/
theorem ownArgs_other (p : Program) {e e' : Expr} (w : Wraps e e') (nl : ∀ t es, e ≠ .list t es)
    (rest : List Expr) : ownArgs p (e' :: rest) = (do let _ ← typeArg p e'; ownArgs p rest) := by
  have plain : ∀ x, (∀ t es, x ≠ .list t es) → (∀ a pre early post, x ≠ .withDrops a pre early post) →
      ∀ pre early post, ownArgs p (withDropsOf x pre early post :: rest) =
        (do let _ ← typeArg p (withDropsOf x pre early post); ownArgs p rest) := by
    intro x nlx ndx pre early post
    rw [ownArgs_withDropsOf,typeArg_withDropsOf,ownArgs.eq_4 _ _ _ (fun t es eq => nlx t es eq)
      (fun a pre early post eq => ndx a pre early post eq)]
  have bare : ∀ x, (∀ t es, x ≠ .list t es) → (∀ a pre early post, x ≠ .withDrops a pre early post) →
      ownArgs p (x :: rest) = (do let _ ← typeArg p x; ownArgs p rest) :=
    fun x nlx ndx => ownArgs.eq_4 _ _ _ (fun t es eq => nlx t es eq) (fun a pre early post eq => ndx a pre early post eq)
  cases w <;> first
    | exact absurd rfl (nl _ _)
    | (apply plain <;> intros <;> exact fun eq => by cases eq)
    | (apply bare <;> intros <;> exact fun eq => by cases eq)

theorem ownArgs_step (p : Program) (es es' : List Expr) (ws : WrapsList es es') {s lowered : State}
    (st : Start p s lowered (releasesList es')) (h : DropBelow p (5 * sizeOf es + 2)) :
    Tracks Eq (ownArgs p es) (ownArgs p es') s lowered := by
  cases ws with
  | nil => simp only [ownArgs]; exact Tracks.pure st.same rfl
  | cons w rest =>
    rename_i e e' es es'
    have tail : ∀ mid out, Same mid out → Frame lowered out →
        Tracks Eq (ownArgs p es) (ownArgs p es') mid out := fun mid out same frame =>
      h.ownArgs es es' mid out (by drop_bound) rest (st.next same frame fun _ m => by simp [releasesList,m])
    have head : Start p s lowered (releasesIn e') := st.sub fun _ m => by simp [releasesList,m]
    by_cases lit : ∃ t xs, e = .list t xs
    · obtain ⟨t,xs,rfl⟩ := lit
      have elems : ∀ xs', WrapsList xs xs' → (∀ q ∈ releasesList xs', q ∈ releasesIn e') →
          Tracks Eq (do ownArgs p xs; ownArgs p es) (do ownArgs p xs'; ownArgs p es') s lowered :=
        fun xs' wx sub => (h.ownArgs xs xs' s lowered (by drop_bound) wx (head.sub sub)).bind
          fun _ _ mid out _ same frame _ => tail mid out same frame
      cases w with
      | intList wx =>
        simp only [ownArgs]
        exact elems _ wx fun _ m => by simpa [releasesIn] using m
      | list _ wx =>
        rw [ownArgs_withDropsOf]
        simp only [ownArgs]
        exact elems _ wx fun _ m => drops_sub (by simpa [releasesIn] using m)
    · have nl : ∀ t xs, e ≠ .list t xs := fun t xs eq => lit ⟨t,xs,eq⟩
      rw [ownArgs_other p w nl,ownArgs.eq_4 _ _ _ (fun t xs eq => nl t xs eq)
        (fun a pre early post eq => w.notDrops a pre early post eq)]
      exact (h.typeArg e e' s lowered (by drop_bound) w head).bind fun _ _ mid out _ same frame _ =>
        tail mid out same frame

/-- Checks that agree with two that track each other track each other. -/
theorem Tracks.agrees {α β : Type} {R : α → β → Prop} {x y : CheckM α} {x' y' : CheckM β}
    {s lowered : State} (h : Tracks R x x' s lowered) (hx : SameOk y x) (hx' : SameOk y' x') :
    Tracks R y y' s lowered := by
  refine ⟨fun a mid run => ?_, fun e run => ?_⟩
  · obtain ⟨b,out,r,same,frame,run'⟩ := h.1 a mid ((hx s _).mp run)
    exact ⟨b,out,r,same,frame,(hx' lowered _).mpr run'⟩
  · obtain ⟨_,run0⟩ := hx.fails run
    obtain ⟨_,run'⟩ := h.2 _ run0
    exact hx'.symm.fails run'

/-- The arguments of a call are tracked by their wrappings, one by one, up
to the releases in the indices of the places they are read from. -/
theorem checkArgs_step (p : Program) (fit : Fit) (callee : Name) (load : ArgLoad) (prms : List Param)
    (args args' : List Expr) (k m : Nat) (ws : WrapsList args args') {s lowered : State}
    (st : Start p s lowered (releasesList args')) (h : DropBelow p (5 * sizeOf args + 2)) :
    Tracks Located (checkArgs p fit callee load prms args k m) (checkArgs p fit callee load prms args' k m)
      s lowered := by
  cases ws with
  | nil =>
    cases prms with
    | nil => simp only [checkArgs]; exact Tracks.pure st.same rfl
    | cons _ _ => simp only [checkArgs]; exact tracks_throw _ _
  | cons w rest =>
    rename_i e e' es es'
    cases prms with
    | nil => simp only [checkArgs]; exact tracks_throw _ _
    | cons prm prms =>
      simp only [checkArgs]
      refine (Tracks.agrees (h.checkArg fit callee prm load (argChecked load e) (argChecked load e') s lowered (by
        have := sizeOf_argChecked_le load e
        drop_bound) (wraps_argChecked load w)
        (st.sub fun q m => by
          simp only [releasesList, List.mem_append]
          exact Or.inl (mem_releasesIn_argChecked m))) (checkArg_agrees _ _ _ _ _ _ _) (checkArg_agrees _ _ _ _ _ _ _)).bind
        fun l l' mid out hl same frame _ => ?_
      refine (h.checkArgs fit callee load prms es es' k m mid out (by drop_bound) rest
        (st.next same frame fun _ m => by simp [releasesList,m])).bind fun r r' mid1 out1 hr same1 _ _ => ?_
      refine Tracks.pure same1 ?_
      simp only [Located,List.map_cons,hl]
      exact congrArg _ hr

end MojoGrimoire.Check.TypeCleanup
