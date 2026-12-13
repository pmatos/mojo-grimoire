import MojoGrimoire.Check.ElaborationDropLeaves

/-!
The type of an operand found from its form (`operandTy`), at an
expression and at a wrapping of it, in two states of the same shape. The
form looks through releases and reads only the declared types of places
and whether a variable hides a function, so it gives the same result, a
failure included, and changes neither state (`Mirror`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- `act'` in `lowered` gives what `act` gives in `s`, a failure included,
and neither changes its state. -/
def Mirror {α : Type} (act act' : CheckM α) (s lowered : State) : Prop :=
  act'.run lowered = (act.run s).map (fun x => (x.1,lowered)) ∧ ∀ a mid, act.run s = .ok (a,mid) → mid = s

theorem Mirror.pure {α : Type} (a : α) (s lowered : State) :
    Mirror (Pure.pure a : CheckM α) (Pure.pure a) s lowered := ⟨rfl,fun _ _ run => by cases run; rfl⟩

theorem Mirror.bind {α β : Type} {act act' : CheckM α} {k k' : α → CheckM β} {s lowered : State}
    (h : Mirror act act' s lowered) (next : ∀ a, Mirror (k a) (k' a) s lowered) :
    Mirror (act >>= k) (act' >>= k') s lowered := by
  obtain ⟨low,stays⟩ := h
  cases hs : act.run s with
  | error e =>
    rw [hs] at low
    refine ⟨?_,fun a mid run => ?_⟩
    · rw [StateT.run_bind,StateT.run_bind,low,hs]; rfl
    · rw [StateT.run_bind,hs] at run; cases run
  | ok pair =>
    obtain ⟨a,m⟩ := pair
    have e := stays a m hs
    subst e
    rw [hs] at low
    obtain ⟨lowK,staysK⟩ := next a
    refine ⟨?_,fun b mid run => ?_⟩
    · rw [StateT.run_bind,StateT.run_bind,low,hs]; exact lowK
    · rw [bind_value hs] at run; exact staysK b mid run

theorem Mirror.ite {α : Type} (c : Prop) [Decidable c] {x y x' y' : CheckM α} {s lowered : State}
    (yes : c → Mirror x x' s lowered) (no : ¬c → Mirror y y' s lowered) :
    Mirror (if c then x else y) (if c then x' else y') s lowered := by
  by_cases h : c
  · rw [ite_eq_left h,ite_eq_left h]; exact yes h
  · rw [ite_eq_right h,ite_eq_right h]; exact no h

/-- The check of a lacked member of a place and of a wrapping of it. -/
theorem mirror_lacked (p : Program) {s lowered : State} (same : Same s lowered) {a b : Place}
    (h : stripPlace a = stripPlace b) (m : Name) :
    Mirror (rejectLackedMember p a m) (rejectLackedMember p b m) s lowered := by
  have lacked : rejectLackedMember p b m = rejectLackedMember p a m := by
    rw [← rejectLackedMember_strip p b,← h,rejectLackedMember_strip]
  refine ⟨?_,fun u mid run => rejectLackedMember_readOnly p a m s mid u run⟩
  rw [lacked,lacked_same p same]
  cases (rejectLackedMember p a m).run s <;> rfl

/-- The type of a place and of a wrapping of it, in two states of the same
shape. -/
theorem mirror_placeTy (p : Program) {s lowered : State} (same : Same s lowered) :
    (q q' : Place) → stripPlace q = stripPlace q' → Mirror (placeTy p q) (placeTy p q') s lowered
  | .var x, .var y, h => by
    simp only [stripPlace,Place.var.injEq] at h
    subst h
    have found := same.access x
    refine ⟨?_,fun t mid run => ?_⟩
    · cases hs : visible x s with
      | none =>
        have hl : visible x lowered = none := by
          cases g : visible x lowered with
          | none => rfl
          | some w => rw [hs,g] at found; cases found
        change lowered.vars.find? (·.name == x) = none at hl
        change s.vars.find? (·.name == x) = none at hs
        simp [placeTy,lookup,findVar,hl,hs]; rfl
      | some v =>
        obtain ⟨w,look,ty,_⟩ := same.fwd x v hs
        simp only [placeTy]
        rw [bind_value (lookup_visible x lowered w look),bind_value (lookup_visible x s v hs),ty]; rfl
    · exact type_readonly p (.var x) s mid t run
  | .field a f, .field b g, h => by
    simp only [stripPlace,Place.field.injEq] at h
    obtain ⟨h,rfl⟩ := h
    simp only [placeTy]
    exact (mirror_lacked p same h f).bind fun _ => (mirror_placeTy p same a b h).bind fun t =>
      ⟨by cases fieldOf p t f <;> rfl,fun _ _ run => by
        cases hf : fieldOf p t f <;> (simp only [placeTy.liftM,hf] at run; cases run; try rfl)⟩
  | .index a i, .index b j, h => by
    simp only [stripPlace,Place.index.injEq] at h
    simp only [placeTy]
    exact (mirror_placeTy p same a b h.1).bind fun t => ⟨by cases indexedOf t <;> rfl,fun _ _ run => by
      cases hf : indexedOf t <;> (simp only [placeTy.liftM,hf] at run; cases run; try rfl)⟩
  | .transferred a, .transferred b, h => by
    simp only [stripPlace,Place.transferred.injEq] at h
    simp only [placeTy]
    exact mirror_placeTy p same a b h
  | .var _, .field .., h | .var _, .index .., h | .var _, .transferred _, h | .field .., .var _, h
  | .field .., .index .., h | .field .., .transferred _, h | .index .., .var _, h | .index .., .field .., h
  | .index .., .transferred _, h | .transferred _, .var _, h | .transferred _, .field .., h
  | .transferred _, .index .., h => by simp [stripPlace] at h

theorem form_withDropsOf (p : Program) (e : Expr) (pre early post : List Place) :
    operandTy.formTy p (withDropsOf e pre early post) = operandTy.formTy p e := by
  unfold withDropsOf; split
  · rfl
  · simp only [operandTy.formTy]

theorem WrapsList.length {es es' : List Expr} : WrapsList es es' → es'.length = es.length
  | .nil => rfl
  | .cons _ rest => by simp only [List.length_cons,rest.length]

/-- A branch on whether a variable hides a name. -/
theorem mirror_hidden {α : Type} {s lowered : State} (same : Same s lowered) (f : Name) {x y : CheckM α}
    (hx : Mirror x x s lowered) (hy : Mirror y y s lowered) :
    Mirror (do if (← findVar f).isSome then x else y) (do if (← findVar f).isSome then x else y) s lowered := by
  have hs : (findVar f).run s = .ok (s.vars.find? (·.name == f),s) := rfl
  have hl : (findVar f).run lowered = .ok (lowered.vars.find? (·.name == f),lowered) := rfl
  have agree : (lowered.vars.find? (·.name == f)).isSome = (s.vars.find? (·.name == f)).isSome := by
    have := congrArg Option.isSome (same.access f)
    simpa [visible] using this.symm
  refine ⟨?_,fun a mid run => ?_⟩
  · rw [bind_value hs,bind_value hl,agree]
    split
    · exact hx.1
    · exact hy.1
  · rw [bind_value hs] at run
    split at run
    · exact hx.2 a mid run
    · exact hy.2 a mid run

/-- A wrapping is the same test's `__invert__` type (`testResultTy`): its
callee keeps its name. -/
theorem testResultTy_wraps (p : Program) {e e' : Expr} (w : Wraps e e') :
    testResultTy p e' = testResultTy p e := by
  cases w with
  | int _ | bool _ | str _ | place _ | transfer _ | intList _ | temp _ => rfl
  | call _ | copy _ | method _ _ | unary _ _ | arith _ _ _ _ | logic _ _ _ | list _ _
  | listInit _ => unfold withDropsOf; split <;> rfl

mutual
/-- The type of an operand found from its form, at an expression and at a
wrapping of it. -/
theorem mirror_form (p : Program) {s lowered : State} (same : Same s lowered) :
    {e e' : Expr} → Wraps e e' → Mirror (operandTy.formTy p e) (operandTy.formTy p e') s lowered
  | _, _, .int _ | _, _, .bool _ | _, _, .str _ => by simp only [operandTy.formTy]; exact Mirror.pure _ _ _
  | _, _, .place w | _, _, .transfer w => by
    simp only [operandTy.formTy]
    exact (mirror_placeTy p same _ _ w.strip).bind fun _ => Mirror.pure _ _ _
  | _, _, .copy w => by
    rw [form_withDropsOf]; simp only [operandTy.formTy]
    exact (mirror_placeTy p same _ _ w.strip).bind fun _ => Mirror.pure _ _ _
  | _, _, .call (f := f) _ => by
    rw [form_withDropsOf]; simp only [operandTy.formTy]
    exact mirror_hidden same f (Mirror.pure _ _ _) (Mirror.pure _ _ _)
  | _, _, .method w ws => by
    rw [form_withDropsOf]; simp only [operandTy.formTy,ws.length]
    exact (mirror_placeTy p same _ _ w.strip).bind fun _ => Mirror.pure _ _ _
  | _, _, .unary (op := op) wa _ => by
    rw [form_withDropsOf]
    cases op with
    | invert =>
      simp only [operandTy.formTy, testResultTy_wraps p wa]
      exact Mirror.pure _ _ _
    | _ => simp only [operandTy.formTy]; exact Mirror.pure _ _ _
  | _, _, .arith (op := op) _ wa wb _ => by
    rw [form_withDropsOf]; simp only [operandTy.formTy]
    apply Mirror.ite
    · intro _
      exact (mirror_form p same wb).bind fun tb => Mirror.ite _ (fun _ => Mirror.pure _ _ _)
        (fun _ => (mirror_form p same wa).bind fun _ => Mirror.pure _ _ _)
    · intro _; exact Mirror.pure _ _ _
  | _, _, .logic (op := op) _ wa wb => by
    rw [form_withDropsOf]; simp only [operandTy.formTy]
    apply Mirror.ite
    · intro _
      exact (mirror_inner p same wb).bind fun tb => Mirror.ite _ (fun _ => Mirror.pure _ _ _)
        (fun _ => (mirror_form p same wa).bind fun _ => Mirror.pure _ _ _)
    · intro _; exact Mirror.pure _ _ _
  | _, _, .intList ws => by
    cases ws with
    | nil => simp only [operandTy.formTy]; exact Mirror.pure _ _ _
    | cons _ rest => cases rest with
      | nil => simp only [operandTy.formTy]; exact Mirror.pure _ _ _
      | cons _ _ => simp only [operandTy.formTy]; exact Mirror.pure _ _ _
  | _, _, .list (t := t) ne ws => by
    rw [form_withDropsOf]
    cases t with
    | unknown =>
      cases ws with
      | nil => simp only [operandTy.formTy]; exact Mirror.pure _ _ _
      | cons w rest =>
        simp only [operandTy.formTy,rest.length]
        exact (mirror_form p same w).bind fun u => (mirror_same p same u rest).bind fun _ => Mirror.pure _ _ _
    | int => simp at ne
    | list _ => simp only [operandTy.formTy]; exact Mirror.pure _ _ _
    | array _ _ => simp only [operandTy.formTy]; exact Mirror.pure _ _ _
    | bool | str | noneType | struct _ => simp only [operandTy.formTy]; exact Mirror.pure _ _ _
  | _, _, .listInit _ => by rw [form_withDropsOf]; simp only [operandTy.formTy]; exact Mirror.pure _ _ _
  | _, _, .temp _ => by simp only [operandTy.formTy]; exact Mirror.pure _ _ _

theorem mirror_inner (p : Program) {s lowered : State} (same : Same s lowered) :
    {e e' : Expr} → WrapsInner e e' → Mirror (operandTy.formTy p e) (operandTy.formTy p e') s lowered
  | _, _, .plain w => mirror_form p same w
  | _, _, .after _ w => by simp only [operandTy.formTy]; exact mirror_form p same w
  | _, _, .placeDrops _ w => by simp only [operandTy.formTy]; exact mirror_form p same (.place w)

theorem mirror_same (p : Program) {s lowered : State} (same : Same s lowered) (u : Option Ty) :
    {es es' : List Expr} → WrapsList es es' → Mirror (operandTy.sameTy p u es) (operandTy.sameTy p u es') s lowered
  | _, _, .nil => by simp only [operandTy.sameTy]; exact Mirror.pure _ _ _
  | _, _, .cons w rest => by
    simp only [operandTy.sameTy]
    exact (mirror_form p same w).bind fun _ => (mirror_same p same u rest).bind fun _ => Mirror.pure _ _ _
end

/-- The type of an operand found from its form, at an expression and at a
wrapping of it, in two states of the same shape. -/
theorem follows_operandTy (p : Program) {s lowered : State} (same : Same s lowered) {e e' : Expr} (w : Wraps e e') :
    Follows Eq (operandTy p e) (operandTy p e') s lowered := by
  obtain ⟨low,stays⟩ := mirror_form p same w
  apply Follows.reads same
  intro r mid run
  unfold operandTy at run ⊢
  cases hs : (operandTy.formTy p e).run s with
  | ok pair =>
    obtain ⟨x,m⟩ := pair
    have e1 := stays x m hs
    subst e1
    rw [hs] at low
    rw [catch_ok hs] at run
    cases run
    exact ⟨rfl,catch_ok low⟩
  | error err =>
    rw [hs] at low
    rw [try_fails _ _ _ _ hs] at run
    cases run
    exact ⟨rfl,by rw [try_fails _ _ _ _ low]; rfl⟩

/-- The type of an operand found from its form never fails: a failure is
no type. -/
theorem operandTy_never (p : Program) (e : Expr) (s : State) (err : CheckError) :
    (operandTy p e).run s ≠ .error err := by
  unfold operandTy
  cases hs : (operandTy.formTy p e).run s with
  | ok pair => rw [catch_ok hs]; simp
  | error e0 => rw [try_fails _ _ _ _ hs]; simp [StateT.run,pure,StateT.pure,Except.pure]

theorem tracks_operandTy (p : Program) {s lowered : State} (same : Same s lowered) {e e' : Expr} (w : Wraps e e') :
    Tracks Eq (operandTy p e) (operandTy p e') s lowered :=
  Tracks.never (follows_operandTy p same w) (operandTy_never p e s)

end MojoGrimoire.Check.TypeCleanup
