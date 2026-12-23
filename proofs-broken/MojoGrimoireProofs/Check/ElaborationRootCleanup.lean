import MojoGrimoireProofs.Check.ElaborationReadableRoot

/-!
Destruction of any ordered list of distinct readable owned roots. The
result records the exact update to each selected variable and preserves
all other bindings, including the outer bindings of shadowed names.
-/

namespace MojoGrimoire.Check.RootCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame

theorem end_cons_owned (terms : Program) (s : State) (before after : List VarState) (x : Name) (ty ret : Ty) (held touched : List Path) (rest : List Place) (target : Option Place)
    (skip : ∀ v ∈ before, v.name ≠ x) (stage : s.phase ≠ .inst) :
  (endDrops terms (.var x :: rest) ret target).run {s with vars := before ++ readable x ty held touched :: after} =
  (endDrops terms rest ret target).run {s with vars := before ++ vacant x ty [[]] :: after} := by
  have absent : before.find? (·.name == x) = none := by simpa using skip
  have read : (lookup x).run {s with vars := before ++ readable x ty held touched :: after} =
      pure (readable x ty held touched,{s with vars := before ++ readable x ty held touched :: after}) := by
    simp [lookup,findVar,readable,absent]
  have dropped := drop_readable terms s x ty held touched before after skip stage false
  have irr : checkDrop terms (.var x) false target = checkDrop terms (.var x) false :=
    checkDrop_target_irrelevant terms (.var x) false target (by simp [splitPlace.indexed])
  have own : (readable x ty held touched).access = .owned := rfl
  simp [endDrops,splitPlace,List.forIn_cons,StateT.run_bind,read,own,dropped,irr]
  rfl

/-- Check the real expression-boundary release of every selected root. -/
theorem end_roots (terms : Program) (s : State) (roots : List Place) (ret : Ty) (target : Option Place)
    (all : ∀ q ∈ roots, Ready q s) (distinct : roots.Nodup) (stage : s.phase ≠ .inst) :
    ∃ out, Consumed roots s out ∧ (endDrops terms roots ret target).run s = .ok (ret,out) := by
  induction roots generalizing s with
  | nil => exact ⟨s,.done s,rfl⟩
  | cons q qs ih =>
    obtain ⟨x,ty,held,touched,rfl,observed⟩ := all q List.mem_cons_self
    obtain ⟨_,before,after,shape,past⟩ := List.find?_eq_some_iff_append.mp observed
    have skip : ∀ v ∈ before, v.name ≠ x := by simpa using past
    let moved := {s with vars := before ++ vacant x ty [[]] :: after}
    obtain ⟨unique,tail⟩ := List.nodup_cons.mp distinct
    have next (z : Place) (hz : z ∈ qs) : Ready z moved := by
      obtain ⟨y,t,hs,ts,rfl,vis⟩ := all z (List.mem_cons_of_mem _ hz)
      have other : y ≠ x := fun eq => unique (eq ▸ hz)
      exact ⟨y,t,hs,ts,rfl,(visible_other s x y ty held touched before after other shape).trans vis⟩
    obtain ⟨out,frame,run⟩ := ih moved next tail stage
    refine ⟨out,.next s skip shape frame,?_⟩
    have step := end_cons_owned terms s before after x ty ret held touched qs target skip stage
    have same : {s with vars := before ++ readable x ty held touched :: after} = s := by rw [← shape]
    rw [same] at step
    exact step.trans run

end MojoGrimoire.Check.RootCleanup
