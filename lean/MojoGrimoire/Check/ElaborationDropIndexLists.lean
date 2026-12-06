import MojoGrimoire.Check.ElaborationDropSubscript

/-!
A list literal as the index of a list or an array (`checkIndex`). The
source checks it as an argument (`checkArg`), and a wrapping of it under
its own wrapper or under the index's second wrapper as a value
(`resultCopyLast`), so the two checks differ. A literal whose type is not
`Int` gives no `Int`, so both fail (`arg_notInt`, `list_notInt`). A
literal of `Int`s is checked the same way in both, up to how a misfit of
its elements is reported (`intElems_fits`), and what the argument reads
late changes nothing (`lateLocs_agrees`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem finishLoads_ok (p : Program) (es : List Expr) (order : LoadOrder) (t : Ty) {s mid : State} {u : Ty}
    (run : (finishGetterLoads p es order t).run s = .ok (u,mid)) : u = t := by
  unfold finishGetterLoads at run
  dsimp only at run
  split at run
  · obtain ⟨_,_,_,done⟩ := bind_success run
    cases done; rfl
  · cases run; rfl

theorem endDrops_ok (p : Program) (ps : List Place) (t : Ty) (target : Option Place) {s mid : State} {u : Ty}
    (run : (endDrops p ps t target).run s = .ok (u,mid)) : u = t := by
  rw [endDrops_loop] at run
  obtain ⟨_,_,_,done⟩ := bind_success run
  cases done; rfl

theorem typedFirst_ok {α : Type} (typing : CheckM Unit) (check : CheckM α) {s : State} {v : α × State}
    (run : (typedFirst typing check).run s = .ok v) : check.run s = .ok v := by
  unfold MojoGrimoire.Check.typedFirst at run
  cases hc : check.run s with
  | error e =>
    rw [try_fails _ _ _ _ hc] at run
    split at run
    · unfold rejectAfter at run
      obtain ⟨_,_,_,thrown⟩ := bind_success run
      cases thrown
    · cases run
  | ok w => rw [catch_ok hc] at run; exact run

theorem copyLast_check {α : Type} (check : CheckM α) {s : State} {v : α × State}
    (run : (copyLast check).run s = .ok v) : check.run s = .ok v := by
  unfold copyLast at run
  cases hc : check.run s with
  | error e =>
    rw [try_fails _ _ _ _ hc] at run
    dsimp only at run
    repeat' (first | (cases run; done) | (obtain ⟨_,_,_,run⟩ := bind_success run) | split at run)
  | ok w => rw [catch_ok hc] at run; exact run

/-- A literal with no type gives an array. -/
theorem unknown_array (p : Program) (a : Bool) (es : List Expr) (l : Bool) (tg : Option Place) (sa : Bool)
    {st mid : State} {u : Ty} (run : (checkExprAs p a (.list .unknown es) l tg sa).run st = .ok (u,mid)) :
    ∃ v n, u = .array v n := by
  cases es with
  | nil => rw [checkExprAs.eq_15] at run; cases run
  | cons e rest =>
    rw [checkExprAs.eq_16] at run
    have lit := copyLast_check _ (typedFirst_ok _ _ run)
    dsimp only at lit
    repeat' (first | (obtain ⟨_,_,_,lit⟩ := bind_success lit) | split at lit)
    all_goals first
      | (cases lit; done)
      | (rw [finishLoads_ok p _ _ _ lit]; exact ⟨_,_,rfl⟩)

/-- A list literal whose type is not `Int` gives no `Int`. -/
theorem list_notInt (p : Program) (asRef : Bool) {t : Ty} (es : List Expr) (late : Bool) (target : Option Place)
    (sa : Bool) (ht : t ≠ .int) {s mid : State} {u : Ty}
    (run : (checkExprAs p asRef (.list t es) late target sa).run s = .ok (u,mid)) : u ≠ .int := by
  by_cases unk : t = .unknown
  · subst unk
    obtain ⟨v,n,rfl⟩ := unknown_array p asRef es late target sa run
    exact fun h => by cases h
  · rw [checkExprAs.eq_19 _ _ _ _ _ _ _ (fun h _ => unk h) (fun _ _ h _ => unk h) (fun _ h _ => ht h) ht] at run
    have body := typedFirst_ok _ _ run
    repeat' (obtain ⟨_,_,_,body⟩ := bind_success body)
    rw [finishLoads_ok p _ _ _ body]; exact ht

/-- A wrapping of a list literal whose type is not `Int` gives no `Int`. -/
theorem wrapped_notInt (p : Program) {t : Ty} (es : List Expr) (pre early post : List Place) (ht : t ≠ .int)
    {s mid : State} {u : Ty}
    (run : (checkExprAs p false (withDropsOf (.list t es) pre early post) false none false).run s = .ok (u,mid)) :
    u ≠ .int := by
  unfold withDropsOf at run
  split at run
  · exact list_notInt p false es false none false ht run
  · rw [checkExprAs.eq_22 _ _ _ _ _ _ _ _ _ (fun _ _ _ eq => by cases eq),
      cleanup_plain p _ false none pre (early ++ post) _ rfl] at run
    obtain ⟨t0,_,inner,rest⟩ := bind_success run
    obtain ⟨_,_,_,ends⟩ := bind_success rest
    rw [endDrops_ok p _ _ _ ends]
    exact list_notInt p false es false none false ht inner

theorem expectArg_ok (fit : Fit) (a b : Ty) {s mid : State} {u : Unit}
    (run : (expectArg fit a b).run s = .ok (u,mid)) : a = b := by
  unfold expectArg at run
  split at run
  · rename_i h; simpa using h
  · cases run

/-- A value passed by `read`, `ref` or `var` is accepted as one. -/
theorem passValue_good (fit : Fit) (callee : Name) {c : Conv} (good : c = .read ∨ c = .ref ∨ c = .owned) :
    passValue fit callee c = pure () := by
  rcases good with rfl | rfl | rfl <;> simp [passValue]

/-- A list literal whose type is not `Int`, passed as the index of a list
or an array, does not fit. -/
theorem arg_notInt (p : Program) {t : Ty} (es : List Expr) (ht : t ≠ .int) {s : State} {r : List Place × Nat}
    {mid : State} : (checkArg p (.overload "__getitem__") "__getitem__" ⟨.read,"idx",.int⟩ .value (.list t es)).run s ≠
      .ok (r,mid) := by
  intro run
  rw [checkArg.eq_def] at run
  simp only [passValue_good _ _ (c := .read) (.inl rfl)] at run
  obtain ⟨_,_,_,run⟩ := bind_success run
  split at run
  · rename_i h; simp [ht] at h
  split at run
  · obtain ⟨_,_,ra,_⟩ := bind_success run
    unfold rejectAfter at ra
    obtain ⟨_,_,_,thrown⟩ := bind_success ra
    cases thrown
  split at run
  all_goals simp only [Bool.not_true,Bool.not_false,Bool.or_false,Bool.false_eq_true,ite_false,ite_true] at run
  all_goals first
    | (obtain ⟨t',_,ce,rest⟩ := bind_success run
       obtain ⟨_,_,ea,_⟩ := bind_success rest
       exact list_notInt p false es false none _ ht ce (expectArg_ok _ _ _ ea).symm)
    | (obtain ⟨_,_,_,run⟩ := bind_success run
       obtain ⟨_,_,_,run⟩ := bind_success run
       obtain ⟨_,_,_,run⟩ := bind_success run
       obtain ⟨t',_,fin,rest⟩ := bind_success run
       obtain ⟨_,_,ea,_⟩ := bind_success rest
       rw [finishLoads_ok p _ _ _ fin] at ea
       exact ht (expectArg_ok _ _ _ ea).symm)

/-- Two checks that always fail. -/
theorem SameSuccess.fails {α : Type} {a b : CheckM α} (ha : ∀ s, ∃ e, a.run s = .error e)
    (hb : ∀ s, ∃ e, b.run s = .error e) : SameSuccess a b := by
  intro s
  obtain ⟨e,h⟩ := ha s
  obtain ⟨e',h'⟩ := hb s
  rw [h,h']; rfl

theorem throw_same {α : Type} (e e' : CheckError) : SameSuccess (throw e : CheckM α) (throw e') :=
  SameSuccess.fails (fun _ => ⟨e,rfl⟩) (fun _ => ⟨e',rfl⟩)

theorem instThrow_same (e e' : CheckError) : SameSuccess (instThrow e) (instThrow e') := by
  unfold instThrow instCheck
  apply SameSuccess.bind (SameSuccess.refl _); intro _
  split
  · exact throw_same _ _
  · exact SameSuccess.refl _

/-- How a call reports a misfit of a literal of `Int`s does not change
whether it is accepted, nor the state it leaves. -/
theorem intElems_fits (p : Program) (f f' : Fit) (es : List Expr) (tp : Below Place Unit es)
    (ck : Below Expr Ty es) : SameSuccess (rejectIntElems p f es tp ck) (rejectIntElems p f' es tp ck) := by
  unfold rejectIntElems rejectIntLiteral
  apply SameSuccess.bind (SameSuccess.refl _); intro st
  apply SameSuccess.bind (SameSuccess.refl _); intro u
  cases u with
  | some u => exact throw_same _ _
  | none =>
    apply SameSuccess.bind (SameSuccess.refl _); intro _
    apply SameSuccess.bind (SameSuccess.refl _); intro _
    apply SameSuccess.bind (SameSuccess.refl _); intro _
    exact instThrow_same _ _

mutual
/-- What an operand reads late changes nothing and never fails. -/
theorem lateLocs_agrees (p : Program) (s : State) (e : Expr) : Agrees (lateLocs p e) s s := by
  match e with
  | .place _ => exact Agrees.ret _ s s
  | .call f args =>
    simp only [lateLocs]
    split
    · exact lateLocsList_agrees p s args
    · exact locsOf_agrees (Same.refl s) p _
  | .withDrops inner pre early post =>
    cases inner with
    | call f args =>
      simp only [lateLocs]
      split
      · exact lateLocsList_agrees p s args
      · exact locsOf_agrees (Same.refl s) p _
    | _ => simp only [lateLocs]; exact locsOf_agrees (Same.refl s) p _
  | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .method .. | .unary .. | .binary .. | .list ..
  | .listInit .. | .temp .. => simp only [lateLocs]; exact locsOf_agrees (Same.refl s) p _
termination_by structural e

theorem lateLocsList_agrees (p : Program) (s : State) (es : List Expr) : Agrees (lateLocsList p es) s s := by
  match es with
  | [] => exact Agrees.ret _ s s
  | e :: es =>
    simp only [lateLocsList]
    exact (lateLocs_agrees p s e).bind fun _ => (lateLocsList_agrees p s es).bind fun _ => Agrees.ret _ s s
termination_by structural es
end

theorem nestedLocs_agrees (p : Program) (s : State) (e : Expr) : Agrees (nestedLocs p e) s s := by
  unfold nestedLocs
  split
  · exact lateLocs_agrees p s _
  · exact Agrees.ret _ s s
  · exact lateLocs_agrees p s _

end MojoGrimoire.Check.TypeCleanup
