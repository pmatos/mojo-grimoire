import MojoGrimoire.Check.ElaborationDropCallFirst

/-!
The order of a call's checks in the step of `TypeCleanup.DropBelow` for a
call. Before its arguments are checked, a call finds the locations they
pass (`locationArgs`); once they are checked, those locations must not
alias a mutable one (`checkExclusive`). At a wrapping of the arguments, the
locations are the source's once the releases in their places' indices are
erased (`PassedRel`, `locationArgs_wraps`): a located operand has the same
origins (`locOf_wraps`), may point into a temporary exactly where the
source may (`tempOrigin_wraps`), and may be changed through exactly where
it may (`mayChange_wraps`). Whether two locations overlap depends only on
their variable and fields, which erasure keeps, so the exclusivity check
fails at the wrapping exactly where it fails at the source
(`tracks_exclusive`). The whole order (`callOrder`) then tracks its source
when the arguments' check does (`tracks_callOrder`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem throughTemp_wraps {q q' : Place} (h : stripPlace q = stripPlace q') : throughTemp q' = throughTemp q := by
  unfold throughTemp; rw [split_wraps h]

theorem throughTemp_agrees {s out : State} (frame : Same s out) (q : Place) : Agrees (throughTemp q) s out := by
  refine ⟨_,rfl,?_⟩
  change Except.ok ((out.vars.find? _).any _,out) = Except.ok ((s.vars.find? _).any _,out)
  have h := frame.access (splitPlace q).1
  unfold visible at h
  cases hs : s.vars.find? (·.name == (splitPlace q).1) <;>
    cases ho : out.vars.find? (·.name == (splitPlace q).1) <;> simp_all

theorem tempOrigin_withDropsOf (p : Program) (direct : Bool) (x : Expr) (pre early post : List Place) :
    tempOrigin p direct (withDropsOf x pre early post) = tempOrigin p direct x := by
  unfold withDropsOf; split
  · rfl
  · rw [tempOrigin.eq_def]

mutual
/-- A wrapping may point into a temporary exactly where the operand it
wraps may. -/
theorem tempOrigin_wraps {s lowered : State} (same : Same s lowered) (p : Program) (direct : Bool) :
    {e e' : Expr} → Wraps e e' → Relates Eq (tempOrigin p direct e) (tempOrigin p direct e') s lowered
  | _, _, .place (p := q) (q := q') w => by
    unfold tempOrigin
    rw [throughTemp_wraps w.strip]
    exact (throughTemp_agrees same q).relates
  | _, _, .call (f := f) (args := args) (args' := args') ws => by
    rw [tempOrigin_withDropsOf]
    unfold tempOrigin
    refine (findVar_relates same f).bind fun v w hv => ?_
    by_cases sv : v.isSome = true
    · have sw : w.isSome = true := hv ▸ sv
      simp only [sv,sw,ite_true]; exact Relates.ret s lowered rfl
    · have sw : ¬w.isSome = true := hv ▸ sv
      simp only [sv,sw,Bool.false_eq_true,ite_false]
      split
      · exact tempArgs_wraps same p direct _ _ ws
      · exact Relates.ret s lowered rfl
  | _, _, .method (p := q) (q := q') (m := m) (args := args) (args' := args') w ws => by
    rw [tempOrigin_withDropsOf]
    unfold tempOrigin
    rw [methodProbe_wraps p w.strip,ws.length]
    refine (probe_agrees same p q (fun t => (methodSig p t m args.length).toOption)).relates.bind fun sig sig' eq => ?_
    subst eq
    split
    · rename_i self params _ os _
      rw [throughTemp_wraps w.strip]
      refine (Agrees.relates (throughTemp_agrees same q)).bind fun b b' eq => ?_
      subst eq
      split
      · exact Relates.ret s lowered rfl
      · exact tempArgs_wraps same p direct os params ws
    · exact Relates.ret s lowered rfl
  | _, _, .int _ | _, _, .bool _ | _, _, .str _ | _, _, .transfer _ | _, _, .intList _
  | _, _, .temp _ => by unfold tempOrigin; exact Relates.ret s lowered rfl
  | _, _, .copy _ | _, _, .unary _ _ | _, _, .arith _ _ _ _ | _, _, .logic _ _ _ | _, _, .list _ _
  | _, _, .listInit _ => by rw [tempOrigin_withDropsOf]; unfold tempOrigin; exact Relates.ret s lowered rfl

theorem tempArgs_wraps {s lowered : State} (same : Same s lowered) (p : Program) (direct : Bool) (os : List Name) :
    (params : List Param) → {args args' : List Expr} → WrapsList args args' →
      Relates Eq (tempArgs p direct os params args) (tempArgs p direct os params args') s lowered
  | prm :: prms, _, _, .cons w ws => by
    unfold tempArgs
    refine (tempOrigin_wraps same p direct w).bind fun b b' eq => ?_
    subst eq
    split
    · exact Relates.ret s lowered rfl
    · exact tempArgs_wraps same p direct os prms ws
  | [], _, _, _ => by unfold tempArgs; exact Relates.ret s lowered rfl
  | _ :: _, _, _, .nil => by unfold tempArgs; exact Relates.ret s lowered rfl
end

theorem mayChange_wraps {q q' : Place} (h : stripPlace q = stripPlace q') : mayChange q' = mayChange q := by
  unfold mayChange; rw [passedMutable_wraps h,split_wraps h]

theorem mayChange_agrees {s out : State} (frame : Same s out) (q : Place) : Agrees (mayChange q) s out := by
  have vars : (out.vars.find? (·.name == (splitPlace q).1)).any (·.access == .refParam) =
      (s.vars.find? (·.name == (splitPlace q).1)).any (·.access == .refParam) := by
    have h := frame.access (splitPlace q).1
    unfold visible at h
    cases hs : s.vars.find? (·.name == (splitPlace q).1) <;>
      cases ho : out.vars.find? (·.name == (splitPlace q).1) <;> simp_all
  obtain ⟨b,hs,ho⟩ := passedMutable_agrees frame q
  have getS : (get : CheckM State).run s = .ok (s,s) := rfl
  have getO : (get : CheckM State).run out = .ok (out,out) := rfl
  refine ⟨b || (s.vars.find? (·.name == (splitPlace q).1)).any (·.access == .refParam),?_,?_⟩
  · unfold mayChange; rw [bind_value getS,bind_value hs]; rfl
  · unfold mayChange; rw [bind_value getO,bind_value ho,vars]; rfl

theorem allM_mayChange {s lowered : State} (same : Same s lowered) :
    (l l' : List Place) → StripEq l l' → Relates Eq (l.allM mayChange) (l'.allM mayChange) s lowered
  | [], [], _ => Relates.ret s lowered rfl
  | q :: l, q' :: l', h => by
    simp only [StripEq,List.map_cons,List.cons.injEq] at h
    simp only [List.allM_cons]
    rw [mayChange_wraps h.1]
    refine (mayChange_agrees same q).relates.bind fun b b' eq => ?_
    subst eq
    split
    · exact allM_mayChange same l l' h.2
    · exact Relates.ret s lowered rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [StripEq] at h

/-- A location passed to a call, its places erased. -/
def passStrip (l : PassedLoc) : PassedLoc :=
  {l with place := stripPlace l.place, places := l.places.map stripPlace}

/-- The locations of a call's arguments at a wrapping are the source's,
erased. -/
def PassedRel (a b : List PassedLoc) : Prop := a.map passStrip = b.map passStrip

theorem passedPlace_wraps {s lowered : State} (same : Same s lowered) (c : Conv) {q q' : Place}
    (h : stripPlace q = stripPlace q') :
    Relates (fun l l' => passStrip l = passStrip l') (passedPlace c q) (passedPlace c q') s lowered := by
  unfold passedPlace
  rw [mayChange_wraps h,throughTemp_wraps h]
  have getS : (get : CheckM State).run s = .ok (s,s) := rfl
  have getO : (get : CheckM State).run lowered = .ok (lowered,lowered) := rfl
  obtain ⟨m,ms,mo⟩ := mayChange_agrees same q
  obtain ⟨t,ts,to⟩ := throughTemp_agrees same q
  refine ⟨_,_,by rw [bind_value getS,bind_value ms,bind_value ts]; rfl,
    by rw [bind_value getO,bind_value mo,bind_value to]; rfl,?_⟩
  simp only [passStrip,h,resolve_wraps same h]

/-- The locations of a call's arguments at a wrapping of them are the
source's, erased. -/
theorem locationArgs_wraps {s lowered : State} (same : Same s lowered) (p : Program) :
    (params : List Param) → {args args' : List Expr} → WrapsList args args' →
      Relates PassedRel (locationArgs p params args) (locationArgs p params args') s lowered
  | prm :: prms, _, _, .cons (e := a) (e' := a') w ws => by
    simp only [locationArgs]
    refine (locationArgs_wraps same p prms ws).bind fun r r' hr => ?_
    by_cases bv : passedByValue p prm = true
    · simp only [bv,ite_true]; exact Relates.ret s lowered hr
    · simp only [bv,Bool.false_eq_true,ite_false]
      refine (locOf_wraps same p w).bind fun l l' hl => ?_
      by_cases pl : ∃ q, a = .place q
      · obtain ⟨q,rfl⟩ := pl
        cases w with
        | place wq =>
          rename_i q'
          rcases hl.cases with ⟨rfl,rfl⟩ | ⟨ls,ls',m,rfl,rfl,hs⟩
          · exact Relates.ret s lowered hr
          · dsimp only
            refine (passedPlace_wraps same prm.conv wq.strip).bind fun x x' hx => Relates.ret s lowered ?_
            simp only [PassedRel,List.map_cons,hx]; rw [hr]
      · have np : ∀ q, a ≠ .place q := fun q eq => pl ⟨q,eq⟩
        have np' : ∀ q, a' ≠ .place q := w.notPlace np
        split
        · rename_i heq; exact (np _ rfl).elim
        · rename_i o os m _
          rcases hl.cases with ⟨h0,_⟩ | ⟨ls,ls',m',h0,rfl,hs⟩
          · cases h0
          · cases h0
            split
            · exact (np' _ rfl).elim
            · rename_i o' os' _ _ heq
              cases heq
              simp only [StripEq,List.map_cons,List.cons.injEq] at hs
              refine (tempOrigin_wraps same p true w).bind fun b b' eq => ?_
              subst eq
              refine (allM_mayChange same (o :: os) (o' :: os') (by simp [StripEq,hs])).bind
                fun c c' eq => ?_
              subst eq
              refine Relates.ret s lowered ?_
              simp only [PassedRel,List.map_cons,passStrip,hs]; rw [hr]
            · rename_i none' _
              cases ls' with
              | nil => simp [StripEq] at hs
              | cons o' os' => exact (none' o' os' m rfl).elim
        · rename_i none1 _
          split
          · exact (np' _ rfl).elim
          · rename_i o' os' m' _
            rcases hl.cases with ⟨_,h0⟩ | ⟨ls,ls',m,rfl,h0,hs⟩
            · cases h0
            · cases h0
              cases ls with
              | nil => simp [StripEq] at hs
              | cons o os => exact (none1 o os _ rfl).elim
          · exact Relates.ret s lowered hr
  | [], _, _, _ => by simp only [locationArgs]; exact Relates.ret s lowered rfl
  | _ :: _, _, _, .nil => by simp only [locationArgs]; exact Relates.ret s lowered rfl

theorem overlaps_strip (a b : Place) : overlaps (stripPlace a) (stripPlace b) = overlaps a b := by
  unfold overlaps; rw [splitPlace_strip,splitPlace_strip]

/-- Whether the exclusivity check rejects the location `l` against the
others. -/
def exclCond (l : PassedLoc) (others : List PassedLoc) : Bool :=
  l.conv == .mutable && others.any (fun o => l.places.any fun a => o.places.any (overlaps a)) ||
    l.lent && others.any (fun o => (l.temp || o.temp) && l.places.any fun a => o.places.any (overlaps a))

theorem exclCond_strip (l : PassedLoc) (others : List PassedLoc) :
    exclCond (passStrip l) (others.map passStrip) = exclCond l others := by
  simp only [exclCond,passStrip,List.any_map,Function.comp_def,overlaps_strip]

/-- The exclusivity check fails at the locations of a wrapping exactly where
it fails at the source's. -/
theorem tracks_exclusive {s lowered : State} (same : Same s lowered) :
    (locs locs' seen seen' : List PassedLoc) → PassedRel locs locs' → PassedRel seen seen' →
      Tracks Eq (checkExclusive.go locs seen) (checkExclusive.go locs' seen') s lowered
  | [], [], _, _, _, _ => by simp only [checkExclusive.go]; exact Tracks.pure same rfl
  | l :: rest, l' :: rest', seen, seen', h, hs => by
    simp only [PassedRel,List.map_cons,List.cons.injEq] at h
    rw [checkExclusive.go,checkExclusive.go]
    dsimp only
    refine Tracks.ite2 ?_ (fun _ => tracks_throw _ _) fun _ =>
      tracks_exclusive same rest rest' (l :: seen) (l' :: seen') h.2 (by simp only [PassedRel,List.map_cons,h.1]; rw [hs])
    change exclCond l' (seen' ++ rest') = true ↔ exclCond l (seen ++ rest) = true
    rw [← exclCond_strip l,← exclCond_strip l',h.1,List.map_append,List.map_append,hs,h.2]
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [PassedRel] at h

theorem copyLast_err {α : Type} {check : CheckM α} {s : State} {e : CheckError} (h : check.run s = .error e) :
    ∃ e', (copyLast check).run s = .error e' := by
  cases hr : (copyLast check).run s with
  | error e' => exact ⟨e',rfl⟩
  | ok pair =>
    exfalso
    unfold copyLast at hr
    rw [try_fails _ _ _ _ h] at hr
    dsimp only at hr
    repeat' (first | (cases hr; done) | (obtain ⟨_,_,_,hr⟩ := bind_success hr) | split at hr)

theorem tracks_copyLast {α β : Type} {R : α → β → Prop} {check : CheckM α} {check' : CheckM β} {s lowered : State}
    (h : Tracks R check check' s lowered) : Tracks R (copyLast check) (copyLast check') s lowered := by
  refine ⟨fun a mid run => ?_,fun e run => ?_⟩
  · obtain ⟨b,out,r,sm,frame,low⟩ := h.1 a mid (copyLast_check check run)
    exact ⟨b,out,r,sm,frame,by unfold copyLast; exact catch_ok low⟩
  · cases hc : check.run s with
    | error e0 =>
      obtain ⟨e',low⟩ := h.2 e0 hc
      exact copyLast_err low
    | ok v => unfold copyLast at run; rw [catch_ok hc] at run; cases run

/-- The order of a call's checks tracks its source when the check of the
arguments does, from the same pair of states, and the locations they pass
are the source's, erased. -/
theorem tracks_callOrder {α β : Type} {R : α → β → Prop} (typing typing' : CheckM Unit) (arity : Option CheckError)
    {locs locs' : List PassedLoc} {check : CheckM α} {check' : CheckM β} {s lowered : State} (rel : PassedRel locs locs')
    (h : Tracks R check check' s lowered) :
    Tracks R (callOrder typing arity locs check) (callOrder typing' arity locs' check') s lowered := by
  unfold callOrder
  refine Tracks.bind (R := R) (S := R) (Tracks.typedFirst ?_) fun a a' mid out r sm _ _ => ?_
  · cases arity with
    | none => exact tracks_copyLast h
    | some err => exact tracks_throw _ _
  · exact (tracks_exclusive sm locs locs' [] [] rel rfl).bind fun _ _ _ _ _ sm' _ _ => Tracks.pure sm' r
