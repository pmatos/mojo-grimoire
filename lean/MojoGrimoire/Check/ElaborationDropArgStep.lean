import MojoGrimoire.Check.ElaborationDropListArg

/-!
The step of `TypeCleanup.DropBelow` for an argument of a call
(`checkArg_step`). A place is passed as a place (`placeArg_tracks`), a
literal of `Int`s is checked as the literal of its elements' wrappings
(`intList_tracks`), another list literal is checked as a value when its
wrapping is (`listArg_tracks`), and any other argument as a value
(`valueArg_tracks`). Only the place arm needs a premise, for a place passed
`mut` or `ref`: where it goes through the element of an `Int`, its
indices are checked again with every check on, outside a quiet start,
and that check must track (`IntElemRerun`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem tracks_passValue {s lowered : State} (same : Same s lowered) (fit : Fit) (callee : Name) (c : Conv) :
    Tracks Eq (passValue fit callee c) (passValue fit callee c) s lowered := by
  cases c with
  | read | ref | owned => rw [passValue_good fit callee (by simp)]; exact Tracks.pure same rfl
  | out | deinit | mutable => exact ⟨fun _ _ run => (by cases run),fun _ _ => ⟨_,rfl⟩⟩

/-- What a literal of `Int`s reads late, at the literal and a wrapping of
its elements. -/
theorem nestedInt_relates {s lowered : State} (same : Same s lowered) (p : Program) {es es' : List Expr}
    (ws : WrapsList es es') : Relates StripEq (nestedLocs p (.list .int es)) (nestedLocs p (.list .int es')) s lowered := by
  cases ws with
  | nil => simp only [nestedLocs]; exact Relates.ret s lowered rfl
  | cons w rest =>
    cases rest with
    | nil => simp only [nestedLocs]; exact lateLocs_wraps same p w
    | cons _ _ => simp only [nestedLocs]; exact Relates.ret s lowered rfl

/-- A literal of `Int`s of any length but 1, as an argument, is checked as
the literal as a value is, up to how a misfit is reported. -/
theorem intLit_same (p : Program) (fit : Fit) (ty : Ty) (es : List Expr) (len : es.length ≠ 1) :
    SameSuccess (do rejectIntElems p fit es (fun q _ => typePlace p q) (fun a _ => checkExprAs p false a); pure ty)
      (do let _ ← checkExprAs p false (.list .int es) false none false; pure ty) := by
  rw [checkExprAs.eq_18 _ _ _ _ _ _ (fun e eq => len (by rw [eq]; rfl))]
  simp only [bind_assoc,pure_bind]
  exact SameSuccess.bind (intElems_fits p _ _ es _ _) fun _ => SameSuccess.refl _

/-- A literal of `Int`s tracks the literal of the wrappings of its
elements. -/
theorem intList_tracks (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad)
    {es es' : List Expr} (ws : WrapsList es es') {s lowered : State} (st : Start p s lowered (releasesIn (.list .int es')))
    (h : DropBelow p (5 * sizeOf (Expr.list .int es) + 3)) :
    Tracks (fun a b => located a = located b) (checkArg p fit callee prm load (.list .int es))
      (checkArg p fit callee prm load (.list .int es')) s lowered := by
  have w : Wraps (.list .int es) (.list .int es') := .intList ws
  rw [checkArg_list,checkArg_list]
  refine (tracks_passValue st.same fit callee prm.conv).bind fun _ _ mid out _ same frame _ => ?_
  have st1 := st.next same frame fun _ m => m
  refine Tracks.bind (R := Eq) ?_ fun t' t'' mid1 out1 eq same1 frame1 _ => ?_
  · unfold litTy
    rw [ws.length]
    simp only [beq_self_eq_true,Bool.true_and,show (Ty.int == Ty.unknown) = false from rfl,Bool.false_and,
      Bool.false_eq_true,ite_false,listTy,Bool.not_false,Bool.true_or,ite_true]
    split
    · rename_i len
      have len : es.length ≠ 1 := by simpa using len
      exact Tracks.ofSame (intLit_same p fit prm.ty es len) (Tracks.toSame
        ((h.expr false _ _ false none false mid out (by omega) w st1).bind fun _ _ _ _ _ same2 _ _ =>
          Tracks.pure same2 rfl) (SameSuccess.symm (intLit_same p fit prm.ty es' (by rw [ws.length]; exact len))))
    · exact h.expr false _ _ false none _ mid out (by omega) w st1
  · subst eq
    refine (tracks_expectArg same1 fit prm.ty t').bind fun _ _ mid2 out2 _ same2 _ _ => ?_
    refine (tracks_mark same2).bind fun k k' _ _ eqk same3 _ _ => ?_
    subst eqk
    exact ((nestedInt_relates same3 p ws).tracks same3).bind fun l l' _ _ hl same4 _ _ =>
      Tracks.pure same4 (by simp only [located]; rw [hl])

/-- The step of `DropBelow` for an argument of a call: it tracks a
wrapping of it, given that the indices of a place passed `mut` or `ref`
through the element of an `Int`, checked again with every check on, do. -/
theorem checkArg_step (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) (e e' : Expr)
    (w : Wraps e e') {s lowered : State} (st : Start p s lowered (releasesIn e')) (h : DropBelow p (5 * sizeOf e + 3))
    (rerun : ∀ q q', e = .place q → e' = .place q' → (prm.conv == .mutable || prm.conv == .ref) = true →
      IntElemRerun p q q' s lowered) :
    Tracks (fun a b => located a = located b) (checkArg p fit callee prm load e) (checkArg p fit callee prm load e')
      s lowered := by
  by_cases pl : ∃ q, e = .place q
  · obtain ⟨q,rfl⟩ := pl
    cases w with
    | place wq => exact placeArg_tracks p fit callee prm load _ _ wq st (h.mono (by simp; omega)) (rerun _ _ rfl rfl)
  by_cases li : ∃ t es, e = .list t es
  · obtain ⟨t,es,rfl⟩ := li
    cases w with
    | intList ws => exact intList_tracks p fit callee prm load ws st h
    | list nt ws => exact listArg_tracks p fit callee prm load nt ws st h
  · exact valueArg_tracks p fit callee prm load w (fun q eq => pl ⟨q,eq⟩) (fun t es eq => li ⟨t,es,eq⟩) st h

end MojoGrimoire.Check.TypeCleanup
