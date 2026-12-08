import MojoGrimoire.Check.ElaborationTypeScope

/-!
Strict and conditional destruction of a typed and writable root or field during ordinary type checking or in unreachable code. The resulting history can change without altering any binding’s declared type or access.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

def Silent (s : State) : Prop :=
  s.live = false ∨ s.phase = .type ∧ s.allChecks = false

theorem skip_flow (s : State) (silent : Silent s) (k : Stage) (err : CheckError) :
    (flowThrowAt k err).run s = .ok ((),s) := by
  rcases silent with dead | ⟨phase,ordinary⟩
  · simp [flowThrowAt,flowCheckAt,dead]; rfl
  · simp [flowThrowAt,flowCheckAt,phase,ordinary,show (Phase.type == Phase.flow) = false from rfl]; rfl

theorem skip_end (p : Program) (s : State) (silent : Silent s) (v : VarState) (path : Path) :
    (checkPartEnd p v path).run s = .ok ((),s) := by
  let touched := (if (above path v.touched).isEmpty then [] else [[]]) ++ atOrBelow path v.touched
  let illegal := cannotEnd p (partTy p v.ty path) (partsWithin path v.uninit) (atOrBelow path v.moved)
    (partsWithin path v.held) touched (atOrBelow path v.pieces) 0
  change (if illegal then flowThrowAt .ends (.partiallyDestroyed v.name) else pure () : CheckM Unit).run s = _
  cases h : illegal <;> first | rfl | exact skip_flow s silent _ _

theorem allowed_drop (p : Program) (s : State) (v : VarState) (q : Place) (path : Path) (before after : List VarState)
    (parts : splitPlace q = (v.name,path)) (skip : ∀ a ∈ before, a.name ≠ v.name) (stage : s.phase ≠ .inst)
    (quiet : Silent s) (ty : Ty)
    (typed : (placeTy p q).run {s with vars := before ++ v :: after} = .ok (ty,{s with vars := before ++ v :: after}))
    (direct : splitPlace.indexed q = false) (plain : (v.access matches .alias ..) = false) (writable : v.access.canChange = true)
    (conditional : Bool) :
    (checkDrop p q conditional).run {s with vars := before ++ v :: after} =
      .ok ((), {s with vars := before ++ movedPart p v path :: after}) := by
  have noinst : (s.phase == .inst) = false := by cases h : s.phase <;> first | rfl | exact False.elim (stage h)
  have empty : before.find? (·.name == v.name) = none := by simpa using skip
  have found : (lookup v.name).run {s with vars := before ++ v :: after} =
      pure (v,{s with vars := before ++ v :: after}) := by simp [lookup,findVar,empty]
  have typed' : (placeTy p q).run {s with vars := before ++ v :: after} = pure (ty,{s with vars := before ++ v :: after}) := typed
  have last : (checkPartEnd p v path).run {s with vars := before ++ v :: after} = pure ((),{s with vars := before ++ v :: after}) := skip_end p {s with vars := before ++ v :: after} quiet v path
  have init : (flowThrow (.uninitializedUse q)).run {s with vars := before ++ v :: after} = pure ((),{s with vars := before ++ v :: after}) := skip_flow {s with vars := before ++ v :: after} quiet _ _
  have final := move_visible p s v q path before after parts skip
  by_cases ready : conditional = true ∨ initialized v.uninit path = true
  all_goals
    simp [checkDrop,dropCall,noinst,typed',parts,found,noOwnOrigin,direct,writable,ready]
    split
    · rename_i h; cases hv : v.access <;> simp [hv] at plain h
    · simp [StateT.run_bind,last,init]
      exact final

theorem silent_drop (p : Program) (s : State) (q : Place) (conditional : Bool) (quiet : Silent s)
    (stage : s.phase ≠ .inst) (legal : Legal p s q) :
    ∃ out, Extends s out ∧ Extends out s ∧ out = {s with vars := out.vars} ∧ (checkDrop p q conditional).run s = .ok ((),out) := by
  obtain ⟨v,t,seen,typed,direct,plain,write⟩ := legal
  obtain ⟨positive,before,after,shape,past⟩ := List.find?_eq_some_iff_append.mp seen
  have nameEq : v.name = (splitPlace q).1 := by simpa using positive
  have parts : splitPlace q = (v.name,(splitPlace q).2) := by rw [nameEq]
  have skip : ∀ a ∈ before, a.name ≠ v.name := by simpa [nameEq] using past
  let changed := movedPart p v (splitPlace q).2
  let out := {s with vars := before ++ changed :: after}
  have start : {s with vars := before ++ v :: after} = s := by rw [← shape]
  refine ⟨out,?_,?_,rfl,?_⟩
  · rw [← start] at ⊢
    exact replace_scope s before after v changed rfl rfl rfl
  · rw [← start] at ⊢
    exact replace_scope s before after changed v rfl rfl rfl
  · have native := allowed_drop p s v q _ before after parts skip stage quiet t (by rwa [start]) direct plain write conditional
    rw [start] at native
    exact native

theorem head_end (p : Program) (s mid : State) (q : Place) (qs : List Place) (ret : Ty) (target : Option Place)
    (v : VarState) (seen : visible (splitPlace q).1 s = some v) (plain : (v.access matches .alias ..) = false)
    (ran : (checkDrop p q false target).run s = .ok ((),mid)) :
    (endDrops p (q::qs) ret target).run s = (endDrops p qs ret target).run mid := by
  have found : (lookup (splitPlace q).1).run s = pure (v,s) := lookup_visible _ s v seen
  have released : (checkDrop p q false target).run s = pure ((),mid) := ran
  cases h : v.access <;> first | contradiction | skip
  all_goals
    simp [endDrops,List.forIn_cons,StateT.run_bind,found,h,released] at plain ⊢

theorem end_schedule (p : Program) (s : State) (targets : List Place) (ret : Ty) (replacement : Option Place)
    (quiet : Silent s) (phase : s.phase ≠ .inst) (eligible : ∀ q ∈ targets, Legal p s q) :
    ∃ out, Extends s out ∧ Extends out s ∧ out = {s with vars := out.vars} ∧ (endDrops p targets ret replacement).run s = .ok (ret,out) := by
  induction targets generalizing s with
  | nil => exact ⟨s,Extends.refl s,Extends.refl s,rfl,rfl⟩
  | cons q qs ih =>
    obtain ⟨v,t,seen,typed,direct,plain,write⟩ := eligible q List.mem_cons_self
    have first : Legal p s q := ⟨v,t,seen,typed,direct,plain,write⟩
    obtain ⟨mid,fwd,bwd,shape,released⟩ := silent_drop p s q false quiet phase first
    have released' : (checkDrop p q false replacement).run s = .ok ((),mid) := by
      rw [checkDrop_target_irrelevant p q false replacement direct]; exact released
    obtain ⟨out,restFwd,restBwd,outShape,checked⟩ := ih mid (by rw [shape]; exact quiet)
      (by rw [shape]; exact phase) (fun u h => (eligible u (List.mem_cons_of_mem _ h)).extends fwd)
    refine ⟨out,fwd.trans restFwd,restBwd.trans bwd,?_,?_⟩
    · exact outShape.trans (congrArg (fun st => {st with vars := out.vars}) shape)
    · obtain ⟨v,t,seen,typed,direct,plain,write⟩ := first
      rw [head_end p s mid q qs ret replacement v seen plain released']
      exact checked

end MojoGrimoire.Check.TypeCleanup
