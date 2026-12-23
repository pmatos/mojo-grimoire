import MojoGrimoireProofs.Check.ElaborationDropLeaves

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
    exact (mirror_placeTy p same a b h).bind fun t => ⟨by cases fieldOf p t f <;> rfl,fun _ _ run => by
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
