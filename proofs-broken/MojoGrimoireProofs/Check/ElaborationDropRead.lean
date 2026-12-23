import MojoGrimoireProofs.Check.ElaborationDropFrame
import MojoGrimoireProofs.Check.ElaborationStorage

/-!
Reading, copying and transferring a place, in two quiet states of the same
shape (`TypeCleanup.Same`), the second at a place equal to the first once
its releases are erased, as a wrapping is (`TypeCleanup.WrapsPlace`). Each of these reads only the place's type and
root, which erasing the releases keeps (`stripPlace`), and the declared
types and access modes of the bindings, so whatever the source gives, the
wrapping gives too, and a transfer changes only the record of its root.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem placeTy_wraps (p : Program) {q q' : Place} (h : stripPlace q = stripPlace q') : placeTy p q = placeTy p q' := by
  rw [← placeTy_strip p q,h,placeTy_strip]

theorem split_wraps {q q' : Place} (h : stripPlace q = stripPlace q') : splitPlace q = splitPlace q' := by
  rw [← splitPlace_strip q,h,splitPlace_strip]

theorem indexed_wraps {q q' : Place} (h : stripPlace q = stripPlace q') :
    splitPlace.indexed q = splitPlace.indexed q' := by
  rw [← indexed_strip q,h,indexed_strip]

theorem follows_placeTy (p : Program) {s lowered : State} (same : Same s lowered) {q q' : Place}
    (h : stripPlace q = stripPlace q') : Follows Eq (placeTy p q) (placeTy p q') s lowered :=
  Follows.reads same fun t mid run => by
    have stays : mid = s := type_readonly p q s mid t run
    subst stays
    rw [← placeTy_wraps p h]
    exact ⟨rfl,preserves_place p mid lowered mid q t same.fwd run⟩

theorem use_readonly (p : Program) (asRef : Bool) (q : Place) : ReadOnly (usePlace p asRef q) := by
  cases asRef
  · exact (read_readonly p q).bind fun t => (readonly_implicit p t).bind fun _ => Preserves.pure t
  · exact read_readonly p q

theorem follows_use (p : Program) (asRef : Bool) {s lowered : State} (same : Same s lowered) (quiet : Silent lowered)
    {q q' : Place} (h : stripPlace q = stripPlace q') :
    Follows Eq (usePlace p asRef q) (usePlace p asRef q') s lowered :=
  Follows.reads same fun t mid run => by
    have stays : mid = s := use_readonly p asRef q s mid t run
    subst stays
    have here := use_place p mid lowered mid q t asRef same.fwd quiet (by rw [same.2]) run
    refine ⟨rfl,?_⟩
    cases asRef
    · exact SameSuccess.ok (copyPlace_sameSuccess p q q' (placeTy_wraps p h) (split_wraps h)) here
    · exact SameSuccess.ok (readPlace_sameSuccess p q q' (placeTy_wraps p h) (split_wraps h)) here

theorem follows_noOwn {s lowered : State} (same : Same s lowered) {q q' : Place} (h : stripPlace q = stripPlace q') :
    Follows Eq (noOwnOrigin q) (noOwnOrigin q') s lowered :=
  Follows.reads same fun b mid run => by
    obtain ⟨stays,here⟩ := noOwn_lowered same q run
    refine ⟨stays,?_⟩
    have eq : noOwnOrigin q' = noOwnOrigin q := by simp only [noOwnOrigin,split_wraps h,indexed_wraps h]
    rw [eq]; exact here

/-- A place that may be transferred in one state may in another of the
same shape, quiet, with the same type; the check changes neither. -/
theorem transferable_lowered (p : Program) {s lowered : State} (same : Same s lowered) (quiet : Silent lowered)
    (q : Place) {t : Ty} {mid : State} (run : (requireTransferable p q).run s = .ok (t,mid)) :
    mid = s ∧ (requireTransferable p q).run lowered = .ok (t,lowered) := by
  unfold requireTransferable at run ⊢
  obtain ⟨t0,u1,typed,rest1⟩ := bind_success run
  have e1 : u1 = s := type_readonly p q s u1 t0 typed
  subst e1
  rw [bind_value (preserves_place p u1 lowered u1 q t0 same.fwd typed)]
  obtain ⟨bad,u2,origin,rest2⟩ := bind_success rest1
  obtain ⟨_,lowOrigin⟩ := noOwn_lowered same q origin
  have e2 : u2 = u1 := noOwn_readonly q u1 u2 bad origin
  subst e2
  rw [bind_value lowOrigin]
  cases bad with
  | true => simp only [ite_true] at rest2; cases rest2
  | false =>
    simp only [Bool.false_eq_true,ite_false] at rest2 ⊢
    obtain ⟨ty,u3,read,rest3⟩ := bind_success rest2
    have e3 : u3 = u2 := read_readonly p q u2 u3 ty read
    subst e3
    obtain ⟨v,u4,found,rest4⟩ := bind_success rest3
    obtain ⟨seen,e4⟩ := lookup_source _ u3 u4 v found
    subst e4
    obtain ⟨w,look,_,access⟩ := same.fwd _ v seen
    rw [bind_value (choose_read p u4 lowered u4 q ty same.fwd quiet read),
      bind_value (lookup_visible _ lowered w look),access]
    cases can : v.access.canChange
    · simp only [can,Bool.false_eq_true,ite_false] at rest4; cases rest4
    · simp only [can,ite_true] at rest4 ⊢
      cases rest4
      exact ⟨rfl,rfl⟩

/-- A transfer changes only the record of its root, in the source and in
the wrapping alike. -/
theorem follows_transfer (p : Program) {s lowered : State} (same : Same s lowered) (quiet : Silent lowered)
    {q q' : Place} (h : stripPlace q = stripPlace q') :
    Follows Eq (transferPlace p q) (transferPlace p q') s lowered := by
  apply Follows.keeps same
  intro t mid run
  unfold transferPlace at run
  obtain ⟨t0,u,req,rest⟩ := bind_success run
  obtain ⟨stays,low⟩ := transferable_lowered p same quiet q req
  subst stays
  obtain ⟨_,u',moved,done⟩ := bind_success rest
  change Except.ok _ = _ at done
  cases done
  obtain ⟨v,seen⟩ := moved_root p q u mid moved
  obtain ⟨w,lookLow,_,_⟩ := same.fwd _ v seen
  obtain ⟨src,srcSame,srcRun⟩ := moved_lookup p q u v seen
  rw [srcRun] at moved
  cases moved
  obtain ⟨out,lowSame,lowRun⟩ := moved_lookup p q lowered w lookLow
  refine ⟨srcSame,out,lowSame,?_⟩
  apply SameSuccess.ok (transferPlace_sameSuccess p q q' (placeTy_wraps p h) (split_wraps h) (indexed_wraps h))
  unfold transferPlace
  rw [bind_value low,bind_value lowRun]
  rfl

end MojoGrimoire.Check.TypeCleanup
