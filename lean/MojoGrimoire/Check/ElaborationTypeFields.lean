import MojoGrimoire.Check.ElaborationTypeRead

/-!
Field paths on ordinary variables and locally bound references. In a quiet extended scope with the same implicit-copy setting, each successful source read by value or by reference gives the same type after the generated cleanup. Each successful explicit copy gives the same type in a quiet extended scope.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

/-- A root or a finite sequence of its named field projections. -/
inductive Fields : Place → Prop where
  | root (x : Name) : Fields (.var x)
  | field {q : Place} (f : Name) : Fields q → Fields (.field q f)

theorem field_path (x : Name) (path : Path) : Fields (partPlace x path) := by
  have loop (p : Place) (hp : Fields p) : Fields (path.foldl .field p) := by
    induction path generalizing p with
    | nil => exact hp
    | cons f tail ih => exact ih _ (.field _ hp)
  exact loop _ (.root x)

theorem field_elab (ctx : Ctx) (q : Place) (after : List Place) (defer : Bool) (field : Fields q) :
    elabPlace ctx q after defer = (q,[]) := by
  induction field generalizing defer with
  | root => rw [elabPlace]
  | field f h ih => rw [elabPlace,ih]

theorem field_indices (p : Program) (q : Place) (field : Fields q) : checkIndices p q = pure () := by
  have tg : throughGetter p q = pure false := by
    induction field with
    | root => rfl
    | field f h ih => rw [throughGetter,ih]
  have none : ∀ typed, indicesOf p typed q = pure () := by
    intro typed
    clear tg
    induction field with
    | root => rw [indicesOf]
    | field f h ih => rw [indicesOf,ih]
  rw [checkIndices_eq,tg]
  simp only [pure_bind,none]

/-- The actual transformation and checker for an arbitrary field read in a
quiet scope that may already contain generated storage and any ownership
history. -/
theorem field_read (ctx : Ctx) (s lowered mid : State) (q : Place) (field : Fields q) (t : Ty)
    (asRef top : Bool) (after : List Place) (target : Option Place)
    (scope : Extends s lowered) (silent : Silent lowered) (policy : lowered.copyChecks = s.copyChecks)
    (source : (checkExprAs ctx.prog asRef (.place q) false target).run s = .ok (t,mid)) :
    (checkExprAs ctx.prog asRef (elabExpr ctx top (.place q) after).out false target).run lowered = .ok (t,lowered) := by
  rw [elabExpr,field_elab ctx _ after false field]
  simp only [checkExprAs,field_indices ctx.prog _ field,pure_bind] at source ⊢
  exact use_place ctx.prog s lowered mid _ t asRef scope silent policy source

theorem type_fields (p : Program) (q : Place) (field : Fields q) (st : State) (t : Ty)
    (typed : (placeTy p q).run st = .ok (t,st)) : (typePlace p q).run st = .ok ((),st) := by
  induction field generalizing t with
  | root x =>
    rw [placeTy] at typed
    obtain ⟨v,u,found,_⟩ := bind_success typed
    obtain ⟨seen,-⟩ := lookup_source x st u v found
    rw [typePlace.eq_1,bind_value (lookup_visible x st v seen)]; rfl
  | @field q f h ih =>
    have whole := typed
    rw [placeTy_field] at typed
    obtain ⟨_,w,checked,rest⟩ := bind_success typed
    have kept : w = st := rejectLackedMember_readOnly p q f st w _ checked
    rw [kept] at checked rest
    obtain ⟨base,u,left,_⟩ := bind_success rest
    have same : u = st := type_readonly p q st u base left
    subst same
    rw [typePlace_field,bind_value checked,bind_value (ih base left),bind_value whole]; rfl

/-- The type probe of a copy of a field path sees the place's type and
restores its starting state. -/
theorem probe_fields (p : Program) (q : Place) (field : Fields q) (st : State) (t : Ty)
    (typed : (placeTy p q).run st = .ok (t,st)) :
    (rejectNoneCopy p q (typePlace p q)).run st =
      (if t == .noneType then .error (.unknownAttribute (typeName t) "copy") else .ok ((),st)) := by
  let body := (do typePlace p q; placeTy p q : CheckM Ty)
  let inner := {st with phase := .type, allChecks := false}
  have frame : Extends st inner := fun _ v seen => ⟨v,seen,rfl,rfl⟩
  have innerTy := preserves_place p st inner st q t frame typed
  have typ : body.run inner = .ok (t,inner) := by
    dsimp only [body]
    rw [bind_value (type_fields p q field inner t innerTy)]
    exact innerTy
  have check : (inTypePhase body).run st = .ok (t,st) := by
    change (body.run inner).bind (fun pair => .ok (pair.1,{pair.2 with phase := st.phase,allChecks := st.allChecks})) = _
    rw [typ]; rfl
  let probe := tryCatch (inTypePhase body) (fun (_ : CheckError) => pure .unknown)
  have tested : probe.run st = .ok (t,st) := by
    change Except.tryCatch ((inTypePhase body).run st) (fun _ => _) = _
    rw [check]
    rfl
  let finish (ty : Ty) : CheckM Unit := if ty == .noneType then throw (CheckError.unknownAttribute (typeName ty) "copy") else pure ()
  have norm : (rejectNoneCopy p q (typePlace p q)).run st = (probe.run st).bind (fun pair => (finish pair.1).run st) := by
    change ((rejectLackedMember p q "copy").run st).bind _ = _
    rw [rejectLackedMember_typed p q _ st st t typed]; rfl
  rw [norm,tested]
  change (finish t).run st = _
  unfold finish
  split <;> rfl

theorem probe_state (p : Program) (q : Place) (typing : CheckM Unit) (st out : State) (u : Unit)
    (ok : (rejectNoneCopy p q typing).run st = .ok (u,out)) : out = st := by
  let probe := tryCatch (inTypePhase (do typing; placeTy p q)) (fun (_ : CheckError) => pure Ty.unknown)
  let finish (ty : Ty) : CheckM Unit := if ty == .noneType then throw (CheckError.unknownAttribute (typeName ty) "copy") else pure ()
  have norm : (rejectNoneCopy p q typing).run st = ((rejectLackedMember p q "copy").run st).bind
      (fun pass => (probe.run pass.2).bind (fun pair => (finish pair.1).run pass.2)) := rfl
  rw [norm] at ok
  cases pass : (rejectLackedMember p q "copy").run st with
  | error e => rw [pass] at ok; contradiction
  | ok checked =>
  have same : checked.2 = st := rejectLackedMember_readOnly p q _ st checked.2 checked.1 pass
  rw [pass] at ok
  change (probe.run checked.2).bind (fun pair => (finish pair.1).run checked.2) = _ at ok
  rw [same] at ok
  cases h : probe.run st with
  | error e => rw [h] at ok; contradiction
  | ok pair =>
    rw [h] at ok
    change (finish pair.1).run st = _ at ok
    unfold finish at ok
    split at ok
    · contradiction
    · change Except.ok (ε := CheckError) ((),st) = .ok (u,out) at ok
      cases ok; rfl

/-- An explicit copy of a field path accepted in the source scope is accepted,
without cleanup, with the same type in any quiet scope that keeps the source's
visible declarations. -/
theorem copy_read (p : Program) (s lowered mid : State) (q : Place) (fields : Fields q) (t : Ty) (asRef : Bool)
    (target : Option Place) (scope : Extends s lowered) (silent : Silent lowered)
    (source : (checkExprAs p asRef (.copy q) false target).run s = .ok (t,mid)) :
    (checkExprAs p asRef (.copy q) false target).run lowered = .ok (t,lowered) := by
  simp only [checkExprAs,field_indices p _ fields,pure_bind] at source ⊢
  obtain ⟨_,s1,reject,reading⟩ := bind_success source
  have restored := probe_state p _ _ s s1 _ reject
  subst restored
  obtain ⟨u,s2,read,rest⟩ := bind_success reading
  have same : s2 = s1 := read_readonly p _ s1 s2 u read
  subst same
  have whole := read
  unfold readPlace at whole
  obtain ⟨ty,s3,typed,_⟩ := bind_success whole
  have same : s3 = s2 := type_readonly p _ s2 s3 ty typed
  subst same
  rw [probe_fields p _ fields s3 ty typed] at reject
  have notNone : (ty == .noneType) = false := by
    cases h : (ty == .noneType)
    · rfl
    · rw [h] at reject; contradiction
  have lowTy := preserves_place p s3 lowered s3 _ ty scope typed
  have probe : (rejectNoneCopy p q (typePlace p q)).run lowered = .ok ((),lowered) := by
    rw [probe_fields p _ fields lowered ty lowTy,notNone]; rfl
  rw [bind_value probe,bind_value (choose_read p s3 lowered s3 _ u scope silent read)]
  unfold requireCopyable at rest ⊢
  by_cases hC : (copyingOf p u == Copying.none) = true
  · rw [ite_eq_left hC] at rest
    cases u <;>
      (simp only [Bool.false_eq_true,ite_true,ite_false] at rest;
       cases rest)
  · rw [ite_eq_right hC] at rest
    obtain ⟨rfl,-⟩ := Prod.mk.inj (Except.ok.inj rest)
    rw [ite_eq_right hC]; rfl

/-- After any sequence of strict legal field or root releases in a quiet state
outside instantiation, all accepted source reads of field paths still give the
same type. This includes local aliases and implicit copies with their policy
respected. -/
theorem after_releases (ctx : Ctx) (s lowered mid : State) (q : Place) (field : Fields q) (t : Ty)
    (asRef top : Bool) (after targets : List Place) (replacement : Option Place)
    (scope : Extends s lowered) (silent : Silent lowered) (phase : lowered.phase ≠ .inst)
    (policy : lowered.copyChecks = s.copyChecks) (eligible : ∀ d ∈ targets, Legal ctx.prog lowered d)
    (source : (checkExprAs ctx.prog asRef (.place q) false replacement).run s = .ok (t,mid)) :
    ∃ out, Extends lowered out ∧ Extends out lowered ∧ out = {lowered with vars := out.vars} ∧
      (do let _ ← endDrops ctx.prog targets .noneType replacement
          checkExprAs ctx.prog asRef (elabExpr ctx top (.place q) after).out false replacement).run lowered = .ok (t,out) := by
  obtain ⟨out,forward,backward,shape,drops⟩ := end_schedule ctx.prog lowered targets .noneType replacement silent phase eligible
  refine ⟨out,forward,backward,shape,?_⟩
  rw [bind_value drops]
  exact field_read ctx s out mid q field t asRef top after replacement (scope.trans forward)
    (by rw [shape]; exact silent) (by rw [shape]; exact policy) source

end MojoGrimoire.Check.TypeCleanup
