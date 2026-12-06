import MojoGrimoire.Check.ElaborationDropValue

/-!
A list literal argument that is not of `Int`s, at the literal and a
wrapping of it. Elaboration may wrap the literal itself, so the source
checks it as a literal (`checkArg`'s literal arm) and the wrapping as a
value (`passExprArg`). Both check the literal as a value of its own type,
whatever the fit (`litTy_same`), so the literal arm agrees with the value
arm at the literal (`listArg_value`), and the two track by the value arm
(`tracks_passExprArg`). The one exception is a literal with no type that
holds an empty literal, passed where no list fits (`EmptyMisfit`): the
source rejects it at once, and the wrapping's check of the literal gives
a list or an array (`unknown_listTy`), which does not fit either.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem holdsEmpty_list (t : Ty) (es : List Expr) : holdsEmpty (.list t es) = (es.isEmpty || es.any holdsEmpty) := by
  cases es with
  | nil => simp [holdsEmpty]
  | cons e rest => rw [holdsEmpty.eq_2 _ _ (fun h => by cases h)]; simp

theorem holdsEmpty_other {e : Expr} (h : ∀ t es, e ≠ .list t es) : holdsEmpty e = false := by
  unfold holdsEmpty
  split
  · exact absurd rfl (h _ _)
  · exact absurd rfl (h _ _)
  · rfl

mutual
/-- A wrapping holds an empty literal only where the expression it wraps
does: a wrapped literal is no literal. -/
theorem empty_wraps : {e e' : Expr} → Wraps e e' → holdsEmpty e' = true → holdsEmpty e = true
  | _, _, .intList ws, h => by
    rw [holdsEmpty_list] at h ⊢
    simp only [Bool.or_eq_true,List.isEmpty_iff] at h ⊢
    rcases h with h | h
    · subst h; cases ws; exact .inl rfl
    · exact .inr (anyEmpty_wraps ws h)
  | _, _, .list (pre := pre) (early := early) (post := post) _ ws, h => by
    unfold withDropsOf at h
    split at h
    · rw [holdsEmpty_list] at h ⊢
      simp only [Bool.or_eq_true,List.isEmpty_iff] at h ⊢
      rcases h with h | h
      · subst h; cases ws; exact .inl rfl
      · exact .inr (anyEmpty_wraps ws h)
    · rw [holdsEmpty_other (fun _ _ eq => by cases eq)] at h; cases h
  | _, _, .int _, h | _, _, .bool _, h | _, _, .str _, h | _, _, .place _, h | _, _, .transfer _, h
  | _, _, .temp _, h => by rw [holdsEmpty_other (fun _ _ eq => by cases eq)] at h; cases h
  | _, _, .copy _, h | _, _, .call _, h | _, _, .method _ _, h | _, _, .unary _ _, h | _, _, .arith _ _ _ _, h
  | _, _, .logic _ _ _, h | _, _, .listInit _, h => by
    rw [holdsEmpty_other (fun _ _ eq => by unfold withDropsOf at eq; split at eq <;> cases eq)] at h; cases h

theorem anyEmpty_wraps : {es es' : List Expr} → WrapsList es es' → es'.any holdsEmpty = true →
    es.any holdsEmpty = true
  | _, _, .nil, h => h
  | _, _, .cons w ws, h => by
    simp only [List.any_cons,Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact .inl (empty_wraps w h)
    · exact .inr (anyEmpty_wraps ws h)
end

/-- A literal with no type that holds an empty literal, passed where no
list or array fits, which the literal arm of `checkArg` rejects. -/
def EmptyMisfit (prm : Param) (t : Ty) (es : List Expr) : Prop :=
  t = .unknown ∧ holdsEmpty (.list t es) = true ∧ listTy prm.ty = false

/-- A literal with no type gives a list or an array. -/
theorem unknown_listTy (p : Program) (a : Bool) (es : List Expr) (l : Bool) (tg : Option Place) (sa : Bool)
    {st mid : State} {u : Ty} (run : (checkExprAs p a (.list .unknown es) l tg sa).run st = .ok (u,mid)) :
    listTy u = true := by
  cases es with
  | nil => rw [checkExprAs.eq_15] at run; cases run
  | cons e rest =>
    rw [checkExprAs.eq_16] at run
    have lit := copyLast_check _ (typedFirst_ok _ _ run)
    dsimp only at lit
    repeat' (first | (obtain ⟨_,_,_,lit⟩ := bind_success lit) | split at lit)
    all_goals first
      | (cases lit; done)
      | (rw [finishLoads_ok p _ _ _ lit]; rfl)

/-- A wrapping of a literal with no type gives a list or an array. -/
theorem wrappedUnknown_listTy (p : Program) (es : List Expr) (pre early post : List Place) (l sa : Bool)
    {st mid : State} {u : Ty}
    (run : (checkExprAs p false (.withDrops (.list .unknown es) pre early post) l none sa).run st = .ok (u,mid)) :
    listTy u = true := by
  rw [checkExprAs.eq_22 _ _ _ _ _ _ _ _ _ (fun _ _ _ eq => by cases eq),
    cleanup_plain p _ l none pre (early ++ post) _ rfl] at run
  obtain ⟨t0,_,inner,rest⟩ := bind_success run
  obtain ⟨_,_,_,ends⟩ := bind_success rest
  rw [endDrops_ok p _ _ _ ends]
  exact unknown_listTy p false es false none false inner

theorem locOf_list (p : Program) (t : Ty) (es : List Expr) (pre early post : List Place) (st : State) :
    (locOf p (withDropsOf (.list t es) pre early post)).run st = .ok (none,st) := by
  show (locOfAs p st.strictOrigins (withDropsOf (.list t es) pre early post)).run st = _
  rw [locOfAs_withDropsOf,locOfAs.eq_def]; rfl

/-- Passing a value argument that is not located: it is a value checked as
such, then read late. -/
def valueArm (p : Program) (fit : Fit) (callee : Name) (prm : Param) (e : Expr) (check : Bool → CheckM Ty)
    (mt : CheckM Unit) : CheckM (List Place × Nat) := do
  if prm.conv == .out || prm.conv == .deinit then throw (CheckError.invalidConvention callee)
  if prm.conv == .mutable then
    mt
    throw (notPlaceError p fit callee e)
  resultCopyLast e fit prm.ty check (returnsRef p e)
  let k ← mark
  pure (← lateLocs p e, k)

theorem passExprArg_none (p : Program) (fit : Fit) (callee : Name) (prm : Param) {e : Expr}
    {check : Bool → CheckM Ty} {mt : CheckM Unit} (hstr : strOverload e fit = false)
    (hloc : ∀ st, (locOf p e).run st = .ok (none,st)) :
    SameSuccess (passExprArg p fit callee prm e check mt) (valueArm p fit callee prm e check mt) := by
  intro st
  rw [passExprArg_eq]
  unfold valueArm
  simp only [hstr,Bool.false_eq_true,ite_false,pure_bind]
  split
  · rfl
  · split
    · rfl
    · rw [bind_value (hloc st)]

theorem resultCopyLast_same (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty) (retry : CheckM Bool) :
    SameSuccess (resultCopyLast e fit t check retry) (do let u ← check false; expectArg fit t u) := by
  intro s
  cases hc : (check false).run s with
  | error e0 =>
    obtain ⟨_,h⟩ := copyLast_fails e fit t check retry hc
    rw [h,StateT.run_bind,hc]; rfl
  | ok pair => rw [copyLast_ok e fit t check retry hc,bind_value hc]

/-- A list literal that is not of `Int`s is given the type of its check
as a value, but where it holds an empty literal and no list fits. -/
theorem litTy_same (p : Program) (fit : Fit) (prm : Param) (load : ArgLoad) {t : Ty} (es : List Expr)
    (ht : t ≠ .int) (ne : ¬EmptyMisfit prm t es) :
    SameSuccess (litTy p fit prm load t es) (checkExprAs p false (.list t es) false none false) := by
  unfold litTy
  have c1 : (t == .int && es.length != 1) = false := by
    cases h : (t == .int)
    · rfl
    · exact absurd (by simpa using h) ht
  have c2 : (t == .unknown && holdsEmpty (.list t es) && !listTy prm.ty) = false := by
    cases hu : (t == .unknown) <;> cases he : holdsEmpty (.list t es) <;> cases hl : listTy prm.ty <;> try rfl
    exact absurd ⟨by simpa using hu,he,hl⟩ ne
  simp only [c1,c2,Bool.false_eq_true,ite_false]
  split
  · rw [list_args p false es _ none _ ht]; exact SameSuccess.refl _
  · rename_i h
    simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_false] at h
    exact typedArm_same p h.1 es false false none false fun u => checkArgs_fits p t _ _ _ es _ _

theorem passValue_good (fit : Fit) (callee : Name) {c : Conv} (good : c = .read ∨ c = .ref ∨ c = .owned) :
    passValue fit callee c = pure () := by
  rcases good with rfl | rfl | rfl <;> simp [passValue]

theorem nestedLocs_list (p : Program) {t : Ty} (es : List Expr) (ht : t ≠ .int) : nestedLocs p (.list t es) = pure [] := by
  unfold nestedLocs
  split
  · rename_i h; cases h; exact absurd rfl ht
  · rfl
  · rename_i h; exact (h _ _ rfl).elim

/-- A list literal argument that is not of `Int`s agrees with the same
literal passed as a value, unless it holds an empty literal and no list
fits. -/
theorem listArg_value (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) {t : Ty}
    (es : List Expr) (ht : t ≠ .int) (ne : ¬EmptyMisfit prm t es) :
    SameSuccess (checkArg p fit callee prm load (.list t es))
      (passExprArg p fit callee prm (.list t es) (argCheck p prm load (.list t es)) (pure ())) := by
  refine SameSuccess.trans ?_ (SameSuccess.symm (passExprArg_none p fit callee prm rfl fun st => by
    simpa only [withDropsOf_nil] using locOf_list p t es [] [] [] st))
  rw [checkArg_list,nestedLocs_list p es ht]
  have late : ∀ k : Nat, SameSuccess (pure ([],k)) (lateLocs p (.list t es) >>= fun l => pure (l,k)) := fun k st => by
    rw [lateLocs_plain p (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)]
    unfold locsOf
    rw [StateT.run_bind,StateT.run_bind,
      (by simpa only [withDropsOf_nil] using locOf_list p t es [] [] [] st :
        (locOf p (.list t es)).run st = .ok (none,st))]; rfl
  have value : SameSuccess (litTy p fit prm load t es) (argCheck p prm load (.list t es) false) := by
    unfold argCheck; rw [list_args p false es _ none _ ht]; exact litTy_same p fit prm load es ht ne
  rcases prm with ⟨c,name,ty⟩
  cases c with
  | out | deinit | mutable => exact SameSuccess.fails (fun _ => ⟨_,rfl⟩) (fun _ => ⟨_,rfl⟩)
  | read | ref | owned =>
    rw [passValue_good fit callee (by simp)]
    simp only [pure_bind]
    refine SameSuccess.trans ?_ (SameSuccess.symm (SameSuccess.bind (resultCopyLast_same _ fit ty _ _)
      fun _ => SameSuccess.refl _))
    simp only [bind_assoc]
    exact SameSuccess.bind value fun u => SameSuccess.bind (SameSuccess.refl _) fun _ =>
      SameSuccess.bind (SameSuccess.refl _) fun k => late k
/-- A literal with no type that holds an empty literal fails as an
argument where no list fits. -/
theorem listArg_fails (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) {t : Ty}
    {es : List Expr} (em : EmptyMisfit prm t es) (st : State) :
    ∃ err, (checkArg p fit callee prm load (.list t es)).run st = .error err := by
  obtain ⟨rfl,he,hl⟩ := em
  have lit : litTy p fit prm load .unknown es =
      rejectAfter (typeArgs p es) (fit.misfit (CheckError.typeMismatch prm.ty .unknown)) := by
    unfold litTy
    simp only [he,hl,show (Ty.unknown == Ty.int) = false from rfl,beq_self_eq_true,Bool.false_and,Bool.true_and,
      Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
  rw [checkArg_list,lit]
  cases hp : (passValue fit callee prm.conv).run st with
  | error e => exact ⟨e,by rw [StateT.run_bind,hp]; rfl⟩
  | ok pair =>
    obtain ⟨err,hr⟩ := rejectAfter_fails (α := Ty) (typeArgs p es) (fit.misfit (CheckError.typeMismatch prm.ty .unknown))
      pair.2
    exact ⟨err,by rw [bind_value hp,StateT.run_bind,hr]; rfl⟩

/-- A value argument that is not located, whose check gives a list or an
array, fails where no list fits. -/
theorem value_listFails (p : Program) (fit : Fit) (callee : Name) (prm : Param) {e : Expr}
    {check : Bool → CheckM Ty} {mt : CheckM Unit} (hstr : strOverload e fit = false)
    (hloc : ∀ st, (locOf p e).run st = .ok (none,st))
    (hck : ∀ st u mid, (check false).run st = .ok (u,mid) → listTy u = true) (nl : listTy prm.ty = false)
    (st : State) : ∃ err, (passExprArg p fit callee prm e check mt).run st = .error err := by
  obtain ⟨err,hn⟩ : ∃ err, (valueArm p fit callee prm e check mt).run st = .error err := by
    unfold valueArm
    dsimp only
    by_cases bad : (prm.conv == .out || prm.conv == .deinit) = true
    · rw [ite_eq_left bad]; exact ⟨_,rfl⟩
    rw [ite_eq_right bad]
    split
    · cases hm : mt.run st with
      | error e0 => exact ⟨e0,by rw [StateT.run_bind,hm]; rfl⟩
      | ok pair => exact ⟨_,by rw [bind_value hm]; rfl⟩
    · have copy : ∃ err, (resultCopyLast e fit prm.ty check (returnsRef p e)).run st = .error err := by
        cases hc : (check false).run st with
        | error e0 => exact copyLast_fails e fit prm.ty check _ hc
        | ok pair =>
          rw [copyLast_ok e fit prm.ty check _ hc]
          cases ha : (expectArg fit prm.ty pair.1).run pair.2 with
          | error e1 => exact ⟨e1,rfl⟩
          | ok out =>
            have eq := expectArg_ok fit prm.ty pair.1 ha
            have lt := hck st pair.1 pair.2 hc
            rw [← eq,nl] at lt; cases lt
      obtain ⟨err,hc⟩ := copy
      exact ⟨err,by rw [StateT.run_bind,hc]; rfl⟩
  have same := passExprArg_none p fit callee prm (check := check) (mt := mt) hstr hloc st
  rw [hn] at same
  cases hr : (passExprArg p fit callee prm e check mt).run st with
  | error err' => exact ⟨err',rfl⟩
  | ok v => rw [hr] at same; cases same

theorem withDropsOf_list (t : Ty) (es : List Expr) (pre early post : List Place) :
    withDropsOf (.list t es) pre early post = .list t es ∨
      withDropsOf (.list t es) pre early post = .withDrops (.list t es) pre early post := by
  unfold withDropsOf; split
  · exact .inl rfl
  · exact .inr rfl

theorem listArg_common (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) {t : Ty}
    {es : List Expr} {x : Expr} (ht : t ≠ .int) (w : Wraps (.list t es) x) {s lowered : State}
    (st : Start p s lowered (releasesIn x)) (h : DropBelow p (5 * sizeOf (Expr.list t es) + 3))
    (agree : ¬EmptyMisfit prm t es →
      SameSuccess (passExprArg p fit callee prm x (argCheck p prm load x) (pure ())) (checkArg p fit callee prm load x))
    (fails : EmptyMisfit prm t es → ∀ st, ∃ err, (checkArg p fit callee prm load x).run st = .error err) :
    Tracks (fun a b => located a = located b) (checkArg p fit callee prm load (.list t es))
      (checkArg p fit callee prm load x) s lowered := by
  by_cases em : EmptyMisfit prm t es
  · refine ⟨fun a mid run => ?_,fun _ _ => fails em lowered⟩
    obtain ⟨err,hf⟩ := listArg_fails p fit callee prm load em s
    rw [hf] at run; cases run
  · refine Tracks.ofSame (listArg_value p fit callee prm load es ht em) (Tracks.toSame ?_ (agree em))
    exact tracks_passExprArg p fit callee prm st.same (strOverload_wraps w fit) (locOf_wraps st.same p w)
      (fun mid out same frame b => h.expr b _ _ _ none _ mid out (by omega) w (st.next same frame fun _ m => m))
      (fun mid out same _ => Tracks.pure same rfl) (fun mid out same => lateLocs_wraps same p w)

/-- A list literal argument that is not of `Int`s tracks a wrapping of
it, wrapped itself or not. -/
theorem listArg_tracks (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) {t : Ty}
    {es es' : List Expr} {pre early post : List Place} (nt : (t == .int) = false) (ws : WrapsList es es')
    {s lowered : State} (st : Start p s lowered (releasesIn (withDropsOf (.list t es') pre early post)))
    (h : DropBelow p (5 * sizeOf (Expr.list t es) + 3)) :
    Tracks (fun a b => located a = located b) (checkArg p fit callee prm load (.list t es))
      (checkArg p fit callee prm load (withDropsOf (.list t es') pre early post)) s lowered := by
  have ht : t ≠ .int := fun eq => by subst eq; simp at nt
  have w : Wraps (.list t es) (withDropsOf (.list t es') pre early post) := .list nt ws
  have hloc := locOf_list p t es' pre early post
  have unk : EmptyMisfit prm t es → listTy prm.ty = false ∧ t = .unknown := fun em => ⟨em.2.2,em.1⟩
  rcases withDropsOf_list t es' pre early post with hx | hx <;> rw [hx] at w st hloc ⊢
  · refine listArg_common p fit callee prm load ht w st h ?_ ?_
    · intro em
      refine SameSuccess.symm (listArg_value p fit callee prm load es' ht fun em' => em ?_)
      exact ⟨em'.1,empty_wraps w em'.2.1,em'.2.2⟩
    · intro em st0
      by_cases em' : EmptyMisfit prm t es'
      · exact listArg_fails p fit callee prm load em' st0
      · obtain ⟨err,hv⟩ := value_listFails p fit callee prm (e := .list t es') (check := argCheck p prm load (.list t es'))
          (mt := pure ()) rfl hloc (fun st1 u mid run => by
            unfold argCheck at run; rw [(unk em).2] at run; exact unknown_listTy p false es' _ none _ run)
          (unk em).1 st0
        have same := listArg_value p fit callee prm load es' ht em' st0
        rw [hv] at same
        cases hr : (checkArg p fit callee prm load (.list t es')).run st0 with
        | error err' => exact ⟨err',rfl⟩
        | ok v => rw [hr] at same; cases same
  · have value := checkArg_value p fit callee prm load (e := .withDrops (.list t es') pre early post)
      (fun _ h => by cases h) (fun _ _ h => by cases h)
    rw [mutableTransfer_other p (fun _ h => by cases h)] at value
    refine listArg_common p fit callee prm load ht w st h (fun _ => by rw [value]; exact SameSuccess.refl _) ?_
    intro em st0
    rw [value]
    exact value_listFails p fit callee prm rfl hloc (fun st1 u mid run => by
      unfold argCheck at run; rw [(unk em).2] at run; exact wrappedUnknown_listTy p es' pre early post _ _ run)
      (unk em).1 st0

end MojoGrimoire.Check.TypeCleanup
