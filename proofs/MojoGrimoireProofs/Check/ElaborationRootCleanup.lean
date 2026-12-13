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

/-- A visible owned root whose whole value is available for a read. -/
def Ready (p : Place) (s : State) : Prop := ∃ x ty held touched, p = .var x ∧ visible x s = some (readable x ty held touched)

/-- The state changes once per root, in order, preserving all other slots. -/
inductive Consumed : List Place → State → State → Prop where
 | done (s) : Consumed [] s s
 | next {x t held touched before after} (s : State) {rest out} (first : ∀ v ∈ before, v.name ≠ x)
     (shape : s.vars = before ++ readable x t held touched :: after)
     (tail : Consumed rest {s with vars := before ++ vacant x t [[]] :: after} out) : Consumed (.var x :: rest) s out

theorem visible_other (s : State) (x y : Name) (t : Ty) (held touched : List Path) (before after : List VarState) (other : y ≠ x)
    (shape : s.vars = before ++ readable x t held touched :: after) :
    visible y {s with vars := before ++ vacant x t [[]] :: after} = visible y s := by
  have neq : (x == y) = false := by simpa using Ne.symm other
  simp [visible,shape,readable,vacant,neq]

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

def Available (ps : List Place) (s : State) := ps.Nodup ∧ ∀ q ∈ ps, Ready q s

theorem Available.filter {ps : List Place} {s : State} (h : Available ps s) (f : Place → Bool) : Available (ps.filter f) s :=
  ⟨h.1.sublist List.filter_sublist,fun q hq => h.2 q (List.mem_filter.mp hq).1⟩

theorem Available.partition {ps : List Place} {s : State} (h : Available ps s) (pred keep : Place → Bool) :
    Available ((ps.filter pred) ++ (ps.filter (!pred ·)).filter keep) s := by
  have left := h.filter pred
  have right := (h.filter (!pred ·)).filter keep
  refine ⟨List.nodup_append.mpr ⟨left.1,right.1,?_⟩,?_⟩
  · intro a ha b hb eq
    subst b
    have yes := (List.mem_filter.mp ha).2
    have no := (List.mem_filter.mp (List.mem_filter.mp hb).1).2
    simp [yes] at no
  · intro q hq
    rcases List.mem_append.mp hq with mem | mem
    · exact left.2 q mem
    · exact right.2 q mem

theorem Consumed.phase {ps s t} (frame : Consumed ps s t) : t.phase = s.phase := by
  induction frame with
  | done => rfl
  | next _ _ _ _ ih => exact ih

theorem Consumed.keeps {ps s t} (frame : Consumed ps s t) (y : Name) (outside : Place.var y ∉ ps) : visible y t = visible y s := by
  induction frame with
  | done => rfl
  | @next x ty held touched before after s ps out skip shape rest ih =>
    have other : y ≠ x := fun eq => outside (eq ▸ List.mem_cons_self)
    exact (ih (fun h => outside (List.mem_cons_of_mem _ h))).trans (visible_other s x y ty held touched before after other shape)

theorem Consumed.append {a b s m t} (before : Consumed a s m) (after : Consumed b m t) : Consumed (a ++ b) s t := by
  induction before with
  | done => exact after
  | next s skip shape tail ih => exact .next s skip shape (ih after)

theorem Available.append_subset {pre post mapped : List Place} {s : State}
    (all : Available (pre ++ post) s) (selected : Available mapped s) (sub : ∀ q ∈ mapped, q ∈ post) :
    Available (pre ++ mapped) s := by
  obtain ⟨left,_,separate⟩ := List.nodup_append.mp all.1
  refine ⟨List.nodup_append.mpr ⟨left,selected.1,fun x hx y hy => separate x hx y (sub _ hy)⟩,?_⟩
  intro q hq
  rcases List.mem_append.mp hq with mem | mem
  · exact all.2 q (List.mem_append_left _ mem)
  · exact selected.2 q mem

end MojoGrimoire.Check.RootCleanup
