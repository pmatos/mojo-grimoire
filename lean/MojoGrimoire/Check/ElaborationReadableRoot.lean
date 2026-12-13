import MojoGrimoire.Check.ElaborationTempPrefix

/-!
A readable owned root can be destroyed with a strict drop. A whole read
allows arbitrary histories of held and touched fields. A successful
explicit copy on reachable flow supplies the necessary initialization
facts directly from its source check.
-/

namespace MojoGrimoire.Check.RootCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame

/-- All of a value may be read. Field writes may have changed the record of
which parts it holds and which enclosing parts it has touched. -/
def readable (x : Name) (t : Ty) (held touched : List Path) : VarState :=
  ⟨x,t,.owned,[],[],held,touched,[]⟩

theorem no_ancestor (hs : List Path) : above [] hs = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  cases p <;> simp [List.isPrefixOf]

theorem filter_none {α : Type} (xs : List α) : xs.filter (fun _ => false) = [] := by
  induction xs <;> simp [*]

theorem clear_all (prog : Program) (t : Ty) (hs : List Path) : initPart prog hs t [] = [] := by
  simp only [initPart,List.isPrefixOf,Bool.not_true,filter_none,List.find?_nil]

/-- A strict or conditional destruction of a readable root erases its recorded
field history and records a single whole-value move. -/
theorem drop_readable (p : Program) (s : State) (x : Name) (t : Ty) (held touched : List Path) (pre post : List VarState)
    (skip : ∀ v ∈ pre, v.name ≠ x) (stage : s.phase ≠ .inst) (conditional : Bool) :
    (checkDrop p (.var x) conditional).run {s with vars := pre ++ readable x t held touched :: post} =
       .ok ((), {s with vars := pre ++ vacant x t [[]] :: post}) := by
  have ph : (s.phase == .inst) = false := by cases h : s.phase <;> first | rfl | exact False.elim (stage h)
  have absent : pre.find? (·.name == x) = none := by simpa using skip
  have found : (lookup x).run {s with vars := pre ++ readable x t held touched :: post} =
      pure (readable x t held touched,{s with vars := pre ++ readable x t held touched :: post}) := by
    simp [lookup,findVar,readable,absent]
  simp [checkDrop,dropCall,noOwnOrigin,placeTy,splitPlace,splitPlace.indexed,ph,found]
  simp [readable,initialized,Access.canChange,checkPartEnd,cannotEnd,partlyBuilt,atOrBelow,partsWithin,no_ancestor,below,
    markMoved,splitPlace,setVar,clear_all,uninitialize,union,partTy,lookup,findVar,absent,List.isPrefixOf,filter_none]
  change Except.ok ((),{s with vars := setVar.go (vacant x t [[]]) (pre ++ readable x t held touched :: post)}) = _
  rw [replace_visible (readable x t held touched) (vacant x t [[]]) rfl pre post skip]
theorem whole_read_iff (uninit moved pieces : List Path) :
    (initialized uninit [] && !(moved ++ pieces).any ([].isPrefixOf ·)) = true ↔ uninit = [] ∧ moved = [] ∧ pieces = [] := by
  cases uninit <;> cases moved <;> cases pieces <;> simp [initialized,List.isPrefixOf]

theorem lookup_visible (x : Name) (s : State) (v : VarState) (seen : visible x s = some v) :
    (lookup x).run s = .ok (v,s) := by
  change s.vars.find? (·.name == x) = some v at seen
  simp [lookup,findVar,seen]; rfl

/-- Copying probes the declared type and restores its starting state. -/
theorem probe_variable (prog : Program) (s : State) (x : Name) (v : VarState) (seen : visible x s = some v) :
    (rejectNoneCopy prog (.var x) (typePlace prog (.var x))).run s =
      (if v.ty == .noneType then .error (.unknownAttribute (typeName v.ty) "copy") else .ok ((),s)) := by
  let body := (do typePlace prog (.var x); placeTy prog (.var x) : CheckM Ty)
  let inner := {s with phase := .type, allChecks := false}
  have lookupInner := lookup_visible x inner v seen
  have typ : body.run inner = .ok (v.ty,inner) := by
    dsimp only [body]
    rw [typePlace.eq_1,placeTy]
    simp only [bind_assoc,pure_bind,StateT.run_bind,lookupInner]
    change ((lookup x).run inner).bind (fun pair => .ok (pair.1.ty,pair.2)) = _
    rw [lookupInner]; rfl
  have check : (inTypePhase body).run s = .ok (v.ty,s) := by
    change (body.run inner).bind (fun pair => .ok (pair.1,{pair.2 with phase := s.phase,allChecks := s.allChecks})) = _
    rw [typ]; rfl
  let probe := tryCatch (inTypePhase body) (fun (_ : CheckError) => pure .unknown)
  have tested : probe.run s = .ok (v.ty,s) := by
    change Except.tryCatch ((inTypePhase body).run s) (fun _ => _) = _
    rw [check]
    rfl
  let finish (ty : Ty) : CheckM Unit := if ty == .noneType then throw (CheckError.unknownAttribute (typeName ty) "copy") else pure ()
  have pass : (rejectLackedMember prog (.var x) "copy").run s = .ok ((),s) :=
    rejectLackedMember_typed prog _ _ s s v.ty (by
      rw [placeTy_var, StateT.run_bind, lookup_visible x s v seen]; rfl)
  have norm : (rejectNoneCopy prog (.var x) (typePlace prog (.var x))).run s = (probe.run s).bind (fun pair => (finish pair.1).run s) := by
    change ((rejectLackedMember prog (.var x) "copy").run s).bind _ = _
    rw [pass]; rfl
  rw [norm,tested]
  change (finish v.ty).run s = _
  unfold finish
  split <;> rfl

/-- The exact reachable-flow verdict on an ordinary named variable. -/
theorem read_root_verdict (prog : Program) (s : State) (x : Name) (v : VarState)
    (seen : visible x s = some v) (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp)
    (phase : s.phase = .flow) (reachable : s.live = true) :
    (readPlace prog (.var x)).run s =
      (if initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·) then .ok (v.ty,s)
       else .error (.uninitializedUse (.var x))) := by
  have found : s.vars.find? (·.name == x) = some v := seen
  cases kind : v.access <;> first | exact False.elim (plain _ _ _ _ kind) | simp [readPlace,placeTy,lookup,findVar,splitPlace,found,kind,requireInit,flowThrow,flowThrowAt,flowCheckAt]
  all_goals split <;> simp [StateT.run_bind]
  all_goals first | rfl | simp [phase,reachable,show (Phase.flow == Phase.flow) = true from rfl,show (Stage.uses == Stage.uses) = true from rfl]; rfl

/-- The complete reachable-flow verdict of an owned-root copy depends only on
its visible binding. A successful copy returns the same state. -/
theorem copy_verdict (prog : Program) (s : State) (x : Name) (v : VarState) (asRef : Bool) (target : Option Place)
    (seen : visible x s = some v) (owned : v.access = .owned) (flow : s.phase = .flow) (reachable : s.live = true) :
    (checkExprAs prog asRef (.copy (.var x)) false target).run s =
      (if v.ty == .noneType then .error (.unknownAttribute (typeName v.ty) "copy")
       else if !(initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·)) then .error (.uninitializedUse (.var x))
       else if copyingOf prog v.ty == Copying.none then
         (if (v.ty matches .list _ | .array ..) then .error (.violatedConstraint v.ty "copy")
          else .error (.notCopyable v.ty))
       else .ok (v.ty,s)) := by
  have plain (os : List Place) (mutable sub tmp : Bool) : v.access ≠ .alias os mutable sub tmp := by
    rw [owned]; intro h; cases h
  have root := read_root_verdict prog s x v seen plain flow reachable
  simp only [checkExprAs,checkIndices,throughGetter,indicesOf]
  rw [StateT.run_bind,probe_variable prog s x v seen]
  split
  · rfl
  · change (StateT.run ((do
        let ty ← readPlace prog (.var x)
        if copyingOf prog ty == Copying.none then
          (if ty matches .list _ | .array .. then throw (CheckError.violatedConstraint ty "copy")
           else throw (CheckError.notCopyable ty))
        else pure ty
        ) : CheckM Ty) s) = _
    rw [StateT.run_bind,root]
    split <;> rename_i h
    · simp only [h,Bool.not_true,Bool.false_eq_true,ite_false]
      change ((if copyingOf prog v.ty == Copying.none then
          (if (v.ty matches .list _ | .array ..) then throw (CheckError.violatedConstraint v.ty "copy")
           else throw (CheckError.notCopyable v.ty))
        else pure v.ty : CheckM Ty).run s) =
        (if copyingOf prog v.ty == Copying.none then
          (if (v.ty matches .list _ | .array ..) then .error (.violatedConstraint v.ty "copy")
           else .error (.notCopyable v.ty))
        else .ok (v.ty,s))
      by_cases hC : (copyingOf prog v.ty == Copying.none) = true
      · simp only [ite_eq_left hC]
        split <;> rfl
      · simp only [ite_eq_right hC]
        rfl
    · have blank : (initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·)) = false := Bool.eq_false_iff.mpr h
      simp only [blank,Bool.not_false,ite_true]
      rfl

/-- Invert the real explicit-copy action, including its type probe. -/
theorem copy_readable (prog : Program) (s mid : State) (x : Name) (v : VarState) (copyTy : Ty) (asRef : Bool) (target : Option Place)
    (visibleVar : visible x s = some v) (owned : v.access = .owned) (flow : s.phase = .flow) (reachable : s.live = true)
    (checked : (checkExprAs prog asRef (.copy (.var x)) false target).run s = .ok (copyTy,mid)) :
    mid = s ∧ v.uninit = [] ∧ v.moved = [] ∧ v.pieces = [] := by
  rw [copy_verdict prog s x v asRef target visibleVar owned flow reachable] at checked
  split at checked
  · contradiction
  · split at checked
    · contradiction
    · rename_i valid
      by_cases hC : (copyingOf prog v.ty == Copying.none) = true
      · rw [ite_eq_left hC] at checked
        by_cases hm : (v.ty matches .list _ | .array ..) = true
        · rw [ite_eq_left hm] at checked
          cases checked
        · rw [ite_eq_right hm] at checked
          cases checked
      · rw [ite_eq_right hC] at checked
        injection checked with pair
        have parts := (whole_read_iff _ _ _).mp (by simpa using valid)
        exact ⟨(congrArg Prod.snd pair).symm,parts⟩

end MojoGrimoire.Check.RootCleanup
