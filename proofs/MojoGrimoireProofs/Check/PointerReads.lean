import MojoGrimoireProofs.Check.ElaborationCallState
import MojoGrimoire.Check.PointerUse
import MojoGrimoire.Check.PassedLoc
import MojoGrimoire.Check.PointerValid

/-!
What the checker asks about pointers (#1822) for values that hold none. The
fragments whose soundness is proved have no pointers, so every such question
has a fixed answer there. The checks of the targets of pointers only read the
state, whatever the types.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A type that holds no pointer names no place that one may point to. -/
theorem originParts_plain : ∀ {t : Ty}, holdsPointer t = false → originParts t = []
  | .list t, h => by simpa only [originParts] using originParts_plain (t := t) (by simpa only [holdsPointer] using h)
  | .array t _, h => by simpa only [originParts] using originParts_plain (t := t) (by simpa only [holdsPointer] using h)
  | .listIter t k, h => by
    cases k with
    | pointer => simp [holdsPointer] at h
    | _ => simpa only [originParts] using originParts_plain (t := t) (by simpa only [holdsPointer] using h)
  | .num _, _ | .bool, _ | .string, _ | .str _, _ | .struct _, _ | .fn .., _ | .noneType, _ | .unknown, _ => rfl

/-- A type that holds no pointer is no pointer. -/
theorem pointerTy_plain {t : Ty} (h : holdsPointer t = false) : pointerTy? t = none := by
  cases t with
  | listIter t k => cases k <;> first | rfl | simp [holdsPointer] at h
  | _ => rfl

theorem isPointer_plain {t : Ty} (h : holdsPointer t = false) : isPointer t = false := by
  simp [isPointer, pointerTy_plain h]

/-- A type that holds no pointer has no shape that a change invalidates. -/
theorem originShapes_plain {t : Ty} (h : holdsPointer t = false) : originShapes t = [] := by
  simp [originShapes, originParts_plain h]

/-- A type that holds no pointer needs no shape to stay. -/
theorem neededShapes_plain {prog : Program} {t : Ty} (h : holdsPointer t = false) : neededShapes prog t = pure [] := by
  simp [neededShapes, originParts_plain h]

/-- A variable that holds no pointer passes the check of the targets of its
pointers. -/
theorem requirePointers_plain {v : VarState} (h : holdsPointer v.ty = false) (p : Place) (reaches : Bool) :
    requirePointers v p reaches = pure () := by
  simp [requirePointers, h]

theorem requireTargets_plain {t : Ty} (h : holdsPointer t = false) (reaches : Bool) :
    requireTargets t reaches = pure () := by
  simp [requireTargets, originParts_plain h]

theorem requireWhole_plain {t : Ty} (h : holdsPointer t = false) : requireWhole t = pure () := by
  simp [requireWhole, originParts_plain h]

/-- A parameter that holds no pointer adds no location to those of the call. -/
theorem pointerLocs_plain (prog : Program) {prm : Param} (h : holdsPointer prm.ty = false) (a : Expr) :
    pointerLocs prog prm a = pure [] := by
  simp [pointerLocs, pointerTy_plain h]

/-- The body of a function that takes no pointer finds no target of one. -/
theorem openTargets_plain : ∀ {t : Ty}, holdsPointer t = false → openTargets t = []
  | .list t, h => by simpa only [openTargets] using openTargets_plain (t := t) (by simpa only [holdsPointer] using h)
  | .array t _, h => by simpa only [openTargets] using openTargets_plain (t := t) (by simpa only [holdsPointer] using h)
  | .listIter t k, h => by
    cases k with
    | pointer => simp [holdsPointer] at h
    | _ => simpa only [openTargets] using openTargets_plain (t := t) (by simpa only [holdsPointer] using h)
  | .num _, _ | .bool, _ | .str _, _ | .string, _ | .noneType, _ | .struct _, _ | .unknown, _ | .fn .., _ => rfl

theorem openStates_plain {fd : FunDecl} (plain : ∀ p ∈ fd.params, holdsPointer p.ty = false) : openStates fd = [] := by
  simp only [openStates, List.flatMap_eq_nil_iff]
  exact fun p mem => openTargets_plain (plain p mem)

/-- A receiver that is no pointer is read again after the arguments. -/
theorem readAgain_plain {t : Ty} (h : holdsPointer t = false) (reads : Bool) (m : Name) : readAgain reads t m = reads := by
  simp [readAgain, isPointer_plain h]

theorem readTarget_plain {t : Ty} (h : holdsPointer t = false) (m : Name) (asRef : Bool) :
    readTarget t m asRef = pure () := by
  simp [readTarget, isPointer_plain h]

/-- Nothing that is no pointer converts to one or is converted to one. -/
theorem pointerConverts_plain {t : Ty} (h : holdsPointer t = false) (u : Ty) : pointerConverts t u = false := by
  simp [pointerConverts, pointerTy_plain h]

/-- A value that holds a pointer does not fit where the wanted type holds none. -/
theorem expectArg_pointer {fit : Fit} {target t : Ty} (h : holdsPointer t = true) (plain : holdsPointer target = false)
    (s : State) (r : Unit × State) : (expectArg fit target t).run s ≠ .ok r := by
  have other : (target == t) = false := by
    rw [beq_eq_false_iff_ne]
    rintro rfl
    rw [h] at plain
    cases plain
  have index : numberIndex fit target t = false := by
    cases t <;> first | (simp only [holdsPointer] at h; cases h; done) | simp [numberIndex, Ty.isNum]
  have converted : converts t target = false := by
    have pointers : pointerConverts t target = false := by simp [pointerConverts, pointerTy_plain plain]
    have views : viewConverts t target = false := by
      unfold viewConverts
      split
      · next u k w l =>
        rw [beq_eq_false_iff_ne]
        rintro rfl
        simp only [holdsPointer] at h plain
        rw [h] at plain
        cases plain
      · rfl
    simp only [converts, pointers, views, Bool.or_false]
    cases t <;> first | (simp only [holdsPointer] at h; cases h; done) | rfl
  have named : nameConverts t target = false := by
    cases t <;> first | (simp only [holdsPointer] at h; cases h; done) | rfl
  unfold expectArg
  simp only [index, other, converted, named, Bool.or_self, Bool.false_eq_true, ite_false]
  exact nofun

/-- Types of one shape hold pointers alike. -/
theorem sameShape_holds : ∀ {t u : Ty}, sameShape t u true = true → holdsPointer t = holdsPointer u
  | .list t, .list u, h => by
    simp only [holdsPointer]
    exact sameShape_holds (t := t) (u := u) (by simpa [sameShape] using h)
  | .array t n, .array u m, h => by
    simp only [holdsPointer]
    exact sameShape_holds (t := t) (u := u) (by simp [sameShape] at h; exact h.2)
  | .fn .., .fn .., _ => rfl
  | t, u, h => by
    unfold sameShape at h
    split at h
    · rfl
    · simp only [holdsPointer]
      exact sameShape_holds (by simpa using h)
    · simp only [holdsPointer]
      exact sameShape_holds (by simp at h; exact h.2)
    · rw [eq_of_beq h]

theorem expectBound_pointer {fit : Fit} {target t : Ty} (h : holdsPointer t = true) (plain : holdsPointer target = false)
    (s : State) (r : Unit × State) : (expectBound fit target t).run s ≠ .ok r := by
  have other : sameShape t target true = false := by
    rw [Bool.eq_false_iff]
    intro same
    rw [sameShape_holds same, plain] at h
    cases h
  unfold expectBound
  simp only [other, Bool.false_eq_true, ite_false]
  cases t <;> first
    | (simp only [holdsPointer] at h; cases h; done)
    | exact expectArg_pointer h plain s r

/-- Reading an argument or a receiver that holds no pointer reads its place. -/
theorem readPassed_plain (prog : Program) (callee : Name) {p : Place} {s : State} {t : Ty}
    (typed : (placeTy prog p).run s = .ok (t, s)) (h : holdsPointer t = false) :
    (readPassed prog callee p).run s = (readPlace prog p).run s := by
  unfold readPassed
  rw [StateT.run_bind, typed]
  refine Eq.trans (b := (if (!holdsPointer t) = true then readPlace prog p else _ : CheckM Ty).run s) rfl ?_
  rw [h]
  rfl

end MojoGrimoire.Check

namespace MojoGrimoire.Check.CallInput

open MojoGrimoire.Core

private theorem flow_readonly (err : CheckError) : ReadOnly (flowThrow err) := by
  unfold flowThrow flowThrowAt flowCheckAt
  refine Preserves.get.bind fun s => ?_
  split <;> first | exact Preserves.pure _ | exact Preserves.throw _

theorem forIn_readonly {α : Type} (xs : List α) (step : α → PUnit → CheckM (ForInStep PUnit))
    (each : ∀ x ∈ xs, ReadOnly (step x .unit)) : ReadOnly (forIn xs PUnit.unit step) := by
  induction xs with
  | nil => exact Preserves.pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine (each x (.head _)).bind fun r => ?_
    cases r with
    | done => exact Preserves.pure _
    | yield => exact ih fun y mem => each y (.tail _ mem)

/-- Requiring that nothing invalidated the pointers of a variable changes
nothing. -/
theorem requireFresh_readonly (v : VarState) (p : Place) : ReadOnly (requireFresh v p) := by
  unfold requireFresh
  refine Preserves.get.bind fun s => ?_
  split <;> first | exact flow_readonly _ | exact Preserves.pure _

/-- Checking the targets of the pointers of a type changes nothing. -/
theorem requireTargets_readonly (t : Ty) (reaches : Bool) : ReadOnly (requireTargets t reaches) := by
  unfold requireTargets
  refine (forIn_readonly _ _ fun q _ => ?_).bind fun _ => Preserves.pure _
  have rest : ReadOnly (do
      if let some w := (← get).vars.find? (·.name == q.root) then
        let path := (splitPlace q.place).2
        unless initialized w.uninit path && !(w.moved ++ w.pieces).any (path.isPrefixOf ·) do
          flowThrow (if reaches || q.steps.contains .element || givenAway w.ty then .uninitializedUse q.place
            else .partiallyDestroyed q.root)
      pure (ForInStep.yield PUnit.unit) : CheckM (ForInStep PUnit)) := by
    refine Preserves.get.bind fun s => ?_
    split
    · dsimp only
      split
      · exact Preserves.pure _
      · exact (flow_readonly _).bind fun _ => Preserves.pure _
    · exact Preserves.pure _
  dsimp only
  split
  · exact (flow_readonly _).bind fun _ => rest
  · exact rest

/-- Checking the pointers of a variable changes nothing. -/
theorem requirePointers_readonly (v : VarState) (p : Place) (reaches : Bool) :
    ReadOnly (requirePointers v p reaches) := by
  unfold requirePointers
  split
  · exact (requireFresh_readonly v p).bind fun _ => requireTargets_readonly v.ty reaches
  · exact Preserves.pure _

end MojoGrimoire.Check.CallInput
