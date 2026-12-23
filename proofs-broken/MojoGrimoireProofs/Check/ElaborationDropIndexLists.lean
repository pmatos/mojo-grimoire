import MojoGrimoireProofs.Check.ElaborationDropSubscript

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

/-- A tracked check keeps tracking when both sides put their copies after
their misfit (`copyLast`): it succeeds and fails as the check does. -/
theorem Tracks.copyLastBoth {α β : Type} {R : α → β → Prop} {act : CheckM α} {act' : CheckM β}
    {s lowered : State} (h : Tracks R act act' s lowered) :
    Tracks R (copyLast act) (copyLast act') s lowered := by
  refine ⟨fun a mid run => ?_, fun e run => ?_⟩
  · obtain ⟨b, out, r, same, frame, low⟩ := h.1 a mid (copyLast_check act run)
    exact ⟨b, out, r, same, frame, copyLast_act_ok act' low⟩
  · obtain ⟨e0, he0⟩ := copyLast_fails_check act run
    obtain ⟨e', low⟩ := h.2 e0 he0
    exact copyLast_act_fails act' low

/-- A tracked check keeps tracking when the source puts its copies after
its misfit (`copyLast`). -/
theorem Tracks.copyLastLeft {α β : Type} {R : α → β → Prop} {act : CheckM α} {act' : CheckM β}
    {s lowered : State} (h : Tracks R act act' s lowered) :
    Tracks R (copyLast act) act' s lowered := by
  refine ⟨fun a mid run => ?_, fun e run => ?_⟩
  · exact h.1 a mid (copyLast_check act run)
  · obtain ⟨e0, he0⟩ := copyLast_fails_check act run
    exact h.2 e0 he0

/-- Both sides of a tracked check that `copyLastIfList` wraps keep
tracking each other. -/
theorem Tracks.copyLastIfListBoth {α β : Type} {R : α → β → Prop} {base : Option Ty}
    {act : CheckM α} {act' : CheckM β} {s lowered : State} (h : Tracks R act act' s lowered) :
    Tracks R (copyLastIfList base act) (copyLastIfList base act') s lowered := by
  cases base with
  | none => exact h
  | some t =>
    cases t with
    | list u => simpa only [copyLastIfList] using h.copyLastBoth
    | int => exact h
    | bool => exact h
    | str => exact h
    | noneType => exact h
    | struct _ => exact h
    | array _ _ => exact h
    | unknown => exact h

/-- A tracked check whose source `copyLastIfList` wraps keeps tracking
the other. -/
theorem Tracks.copyLastIfListLeft {α β : Type} {R : α → β → Prop} {base : Option Ty}
    {act : CheckM α} {act' : CheckM β} {s lowered : State} (h : Tracks R act act' s lowered) :
    Tracks R (copyLastIfList base act) act' s lowered := by
  cases base with
  | none => exact h
  | some t =>
    cases t with
    | list u => simpa only [copyLastIfList] using h.copyLastLeft
    | int => exact h
    | bool => exact h
    | str => exact h
    | noneType => exact h
    | struct _ => exact h
    | array _ _ => exact h
    | unknown => exact h

/-- A list literal whose type is not `Int` gives no `Int`. -/
theorem list_notInt (p : Program) (asRef : Bool) {t : Ty} (es : List Expr) (late : Bool) (target : Option Place)
    (sa : Bool) (ht : t ≠ .int) {s mid : State} {u : Ty}
    (run : (checkExprAs p asRef (.list t es) late target sa).run s = .ok (u,mid)) : u ≠ .int := by
  by_cases unk : t = .unknown
  · subst unk
    cases es with
    | nil => rw [checkExprAs.eq_15] at run; cases run
    | cons e rest =>
      rw [checkExprAs.eq_16] at run
      have lit := copyLast_check _ (typedFirst_ok _ _ run)
      dsimp only at lit
      repeat' (first | (obtain ⟨_,_,_,lit⟩ := bind_success lit) | split at lit)
      all_goals first
        | (cases lit; done)
        | (rw [finishLoads_ok p _ _ _ lit]; simp)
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

theorem expectLiteralArg_ok (fit : Fit) (callee : Name) {a : Ty} (ha : a ≠ .bool) (es : List Expr)
    (b : Ty) {s mid : State} {u : Unit} (run : (expectLiteralArg fit callee a es b).run s = .ok (u,mid)) :
    a = b := by
  rw [expectLiteralArg_notBool fit callee ha] at run
  exact expectArg_ok fit a b run

/-- A list literal whose type is not `Int`, passed as the index of a list
or an array, does not fit. -/
theorem arg_notInt (p : Program) {t : Ty} (es : List Expr) (ht : t ≠ .int) {s : State} {r : List Place × Nat}
    {mid : State} : (checkArg p (.overload "__getitem__") "__getitem__" ⟨.read,"idx",.int⟩ .value (.list t es)).run s ≠
      .ok (r,mid) := by
  intro run
  rw [checkArg.eq_def] at run
  replace run := (deferList?_agrees _ _ _ _ s _).mp run
  simp only [passValue_read] at run
  obtain ⟨_,_,_,run⟩ := bind_success run
  obtain ⟨_,_,_,run⟩ := bind_success run
  split at run
  · rename_i h; simp [ht] at h
  split at run
  · obtain ⟨_,_,ra,_⟩ := bind_success run
    have h : (emptyMisfit (.overload "__getitem__") "__getitem__" .int es == .noMatchingInit .bool) = false := by
      cases es <;> first | rfl | simp [emptyMisfit, boolInitSite, Fit.misfit]
    simp only [rejectEmpty, h, Bool.false_and, Bool.false_eq_true, ite_false] at ra
    obtain ⟨_,_,_,ra⟩ := bind_success ra
    unfold rejectAfter at ra
    obtain ⟨_,_,_,thrown⟩ := bind_success ra
    cases thrown
  split at run
  all_goals simp only [Bool.not_true,Bool.not_false,Bool.or_false,Bool.false_eq_true,ite_false,ite_true] at run
  all_goals first
    | (obtain ⟨t',_,ce,rest⟩ := bind_success run
       obtain ⟨_,_,ea,_⟩ := bind_success rest
       exact list_notInt p false es false none _ ht ce
         (expectLiteralArg_ok _ _ (a := .int) nofun _ _ ea).symm)
    | (obtain ⟨_,_,_,run⟩ := bind_success run
       obtain ⟨_,_,_,run⟩ := bind_success run
       obtain ⟨_,_,_,run⟩ := bind_success run
       obtain ⟨t',_,fin,rest⟩ := bind_success run
       obtain ⟨_,_,ea,_⟩ := bind_success rest
       rw [finishLoads_ok p _ _ _ fin] at ea
       exact ht (expectLiteralArg_ok _ _ (a := .int) nofun _ _ ea).symm)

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
