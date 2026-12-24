import MojoGrimoireProofs.Soundness.RefOrigins

/-!
Leaving a scope keeps the agreement between the checker's references and
the run's (`RefFrame`). Leaving a scope drops the newest variables, and the
agreement needs the origins of each reference that stays to stay too.
`Rooted` says that each origin starts from a variable in scope, and not
which of the two is newer. The positional condition (`PositionalRooted`)
says that too: the origins of each reference start from variables declared
before it, which are no references. So dropping the newest variables never
drops an origin of a reference that stays (`PositionalRooted.drop`), and
the agreement holds again for the variables of the outer scope
(`RefFrame.exit_positional`).

The condition holds where a function starts (`PositionalRooted.start`),
its constructor `cons` is the case of a new variable, and a change to which
parts are initialized keeps it (`PositionalRooted.aligned`). The shared
frame carries it, and `ScalarFrameAt.exit` uses `RefFrame.exit_positional`,
so this module must not import `ScalarFrame`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp
open MojoGrimoire.Check.RefFacts MojoGrimoire.Check.TypeCleanup

/-- The origins of each reference in `vars`, newest first, start from
variables declared before the reference that are no references. A
reference whose only origin is a whole variable, and which may point into
no temporary, has that variable's type, and the variable may change when
the reference may be changed through. -/
inductive PositionalRooted : List VarState → Prop where
  | nil : PositionalRooted []
  | cons {v : VarState} {vars : List VarState}
      (origins : ∀ os ss m tmp, v.access = .alias os ss m tmp → ∀ o ∈ os,
        ∃ w, vars.find? (·.name == (splitPlace o).1) = some w ∧ ¬ w.access matches .alias ..)
      (typed : ∀ y ss m, v.access = .alias [.var y] ss m false → ∀ w,
        vars.find? (·.name == y) = some w → w.ty = v.ty)
      (mutable : ∀ y ss, v.access = .alias [.var y] ss true false → ∀ w,
        vars.find? (·.name == y) = some w → w.access.canChange = true)
      (tail : PositionalRooted vars) : PositionalRooted (v :: vars)

/-- Where no variable is a reference, as at the start of a function, the
positional condition holds. -/
theorem PositionalRooted.start {vars : List VarState} (plain : ∀ v ∈ vars, ¬ v.access matches .alias ..) :
    PositionalRooted vars := by
  induction vars with
  | nil => exact .nil
  | cons v vars ih =>
    exact .cons (fun _ _ _ _ access => absurd (by rw [access]) (plain v List.mem_cons_self))
      (fun _ _ _ access => absurd (by rw [access]) (plain v List.mem_cons_self))
      (fun _ _ access => absurd (by rw [access]) (plain v List.mem_cons_self))
      (ih fun w member => plain w (List.mem_cons_of_mem _ member))

/-- The positional condition depends on the names, the types and the access
of the variables, and not on which of their parts are initialized. -/
theorem PositionalRooted.aligned {vars other : List VarState} (positional : PositionalRooted vars)
    (same : Aligned vars other) : PositionalRooted other := by
  induction positional generalizing other with
  | nil =>
    cases other with
    | nil => exact .nil
    | cons _ _ => cases same
  | @cons v vars origins typed mutable _ ih =>
    cases other with
    | nil => cases same
    | cons w tail =>
      simp only [Aligned, List.map_cons, List.cons.injEq, bindingKey, Prod.mk.injEq] at same
      obtain ⟨⟨_, ty, access⟩, keys⟩ := same
      refine .cons (fun os ss m tmp alias o mem => ?_) (fun y ss m alias u seen => ?_)
        (fun y ss alias u seen => ?_) (ih keys)
      · obtain ⟨old, found, plain⟩ := origins os ss m tmp (access.trans alias) o mem
        obtain ⟨new, seen, _, retained⟩ := Aligned.find keys _ old found
        exact ⟨new, seen, by rw [retained]; exact plain⟩
      · obtain ⟨old, found, -⟩ := origins _ ss m false (access.trans alias) (.var y) (List.mem_singleton_self _)
        replace found : vars.find? (·.name == y) = some old := by simpa [splitPlace] using found
        obtain ⟨new, again, sameTy, -⟩ := Aligned.find keys _ old found
        rw [again] at seen
        cases seen
        rw [sameTy, typed y ss m (access.trans alias) old found, ty]
      · obtain ⟨old, found, -⟩ := origins _ ss true false (access.trans alias) (.var y) (List.mem_singleton_self _)
        replace found : vars.find? (·.name == y) = some old := by simpa [splitPlace] using found
        obtain ⟨new, again, -, sameAccess⟩ := Aligned.find keys _ old found
        rw [again] at seen
        cases seen
        rw [sameAccess]
        exact mutable y ss (access.trans alias) old found

/-- Dropping the newest variables keeps the positional condition. -/
theorem PositionalRooted.drop {vars : List VarState} (positional : PositionalRooted vars) (cut : Nat) :
    PositionalRooted (vars.drop cut) := by
  induction cut generalizing vars with
  | zero => exact positional
  | succ cut ih =>
    cases positional with
    | nil => exact .nil
    | cons _ _ _ rest => exact ih rest

/-- When the names are distinct, the positional condition gives that each
origin starts from a variable in scope that is no reference. -/
theorem PositionalRooted.rooted {vars : List VarState} (positional : PositionalRooted vars)
    (distinct : (vars.map VarState.name).Nodup) : Rooted vars := by
  induction positional with
  | nil =>
    intro x v os ss m tmp found
    cases found
  | @cons v vars origins _ _ _ ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    refine (ih tailDistinct).push (List.find?_eq_none.mpr fun w mem equal => fresh ?_) origins
    exact eq_of_beq equal ▸ List.mem_map_of_mem mem

/-- When the names are distinct, a reference into a whole variable has
that variable's type. -/
theorem PositionalRooted.rootTy {vars : List VarState} (positional : PositionalRooted vars)
    (distinct : (vars.map VarState.name).Nodup) {x y : Name} {v w : VarState} {ss : List Shape} {m : Bool}
    (found : vars.find? (·.name == x) = some v) (access : v.access = .alias [.var y] ss m false)
    (root : vars.find? (·.name == y) = some w) : w.ty = v.ty := by
  induction positional with
  | nil => cases found
  | @cons u tail origins typed _ rest ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    have past {z : Name} {t : VarState} (seen : tail.find? (·.name == z) = some t) : u.name ≠ z := fun eq =>
      fresh (eq ▸ (by simpa using List.find?_some seen : t.name = z) ▸
        List.mem_map_of_mem (List.mem_of_find?_eq_some seen))
    by_cases hit : u.name = x
    · rw [List.find?_cons_of_pos (by simp [hit])] at found
      cases found
      obtain ⟨t, seen, -⟩ := origins _ ss m false access (.var y) (List.mem_singleton_self _)
      replace seen : tail.find? (·.name == y) = some t := by simpa [splitPlace] using seen
      rw [List.find?_cons_of_neg (by simpa using past seen)] at root
      exact typed y ss m access w root
    · rw [List.find?_cons_of_neg (by simpa using hit)] at found
      obtain ⟨t, seen, -⟩ := rest.rooted tailDistinct x v _ ss m false found access (.var y)
        (List.mem_singleton_self _)
      replace seen : tail.find? (·.name == y) = some t := by simpa [splitPlace] using seen
      rw [List.find?_cons_of_neg (by simpa using past seen)] at root
      exact ih tailDistinct found root

/-- When the names are distinct, the variable that a reference into a
whole variable points into may change when the reference may be changed
through. -/
theorem PositionalRooted.rootMutable {vars : List VarState} (positional : PositionalRooted vars)
    (distinct : (vars.map VarState.name).Nodup) {x y : Name} {v w : VarState} {ss : List Shape}
    (found : vars.find? (·.name == x) = some v) (access : v.access = .alias [.var y] ss true false)
    (root : vars.find? (·.name == y) = some w) : w.access.canChange = true := by
  induction positional with
  | nil => cases found
  | @cons u tail origins _ mutable rest ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    have past {z : Name} {t : VarState} (seen : tail.find? (·.name == z) = some t) : u.name ≠ z := fun eq =>
      fresh (eq ▸ (by simpa using List.find?_some seen : t.name = z) ▸
        List.mem_map_of_mem (List.mem_of_find?_eq_some seen))
    by_cases hit : u.name = x
    · rw [List.find?_cons_of_pos (by simp [hit])] at found
      cases found
      obtain ⟨t, seen, -⟩ := origins _ ss true false access (.var y) (List.mem_singleton_self _)
      replace seen : tail.find? (·.name == y) = some t := by simpa [splitPlace] using seen
      rw [List.find?_cons_of_neg (by simpa using past seen)] at root
      exact mutable y ss access w root
    · rw [List.find?_cons_of_neg (by simpa using hit)] at found
      obtain ⟨t, seen, -⟩ := rest.rooted tailDistinct x v _ ss true false found access (.var y)
        (List.mem_singleton_self _)
      replace seen : tail.find? (·.name == y) = some t := by simpa [splitPlace] using seen
      rw [List.find?_cons_of_neg (by simpa using past seen)] at root
      exact ih tailDistinct found root

/-- When the names are distinct, a variable found after the newest ones are
dropped is the one found before. -/
theorem find_kept_scope {vars : List VarState} {cut : Nat} {x : Name} {v : VarState}
    (distinct : (vars.map VarState.name).Nodup)
    (found : (vars.drop cut).find? (·.name == x) = some v) :
    vars.find? (·.name == x) = some v := by
  induction cut generalizing vars with
  | zero => exact found
  | succ cut ih =>
    cases vars with
    | nil => cases found
    | cons top tail =>
      obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
      have kept := ih tailDistinct (by simpa using found)
      have named : v.name = x := by simpa using List.find?_some kept
      have different : top.name ≠ x := fun eq =>
        fresh ((named.trans eq.symm) ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some kept))
      simpa [beq_eq_false_iff_ne.mpr different] using kept

/-- The agreement on references depends only on how the variables are bound. -/
theorem RefFrame.sameLookup {vars : List VarState} {env other : Env} (frame : RefFrame vars env)
    (same : ∀ v ∈ vars, other.lookup v.name = env.lookup v.name) : RefFrame vars other := by
  have kept {x : Name} {v : VarState} (found : vars.find? (·.name == x) = some v) :
      other.lookup x = env.lookup x := by
    have name : v.name = x := by simpa using List.find?_some found
    exact name ▸ same v (List.mem_of_find?_eq_some found)
  refine ⟨frame.rooted, fun x v os ss m found access => ?_⟩
  obtain ⟨b, bound, o, member, here⟩ := frame.origins x v os ss m found access
  obtain ⟨w, foundOrigin, _⟩ := frame.rooted x v os ss m false found access o member
  exact ⟨b, (kept found).trans bound, o, member, here.congr (kept foundOrigin)⟩

/-- Leaving a nested scope keeps the agreement on references. The outer
variables, `vars.drop cut`, are bound as they were in the outer environment
`env`, and each reference among them is still bound at one of its
origins. -/
theorem RefFrame.exit_positional {vars : List VarState} {locals env : Env}
    (frame : RefFrame vars (locals ++ env)) (positional : PositionalRooted vars) (cut : Nat)
    (varsDistinct : (vars.map VarState.name).Nodup)
    (kept : ∀ v ∈ vars.drop cut, (locals ++ env).lookup v.name = env.lookup v.name) :
    RefFrame (vars.drop cut) env := by
  have keptDistinct : ((vars.drop cut).map VarState.name).Nodup := by
    rw [List.map_drop]
    exact varsDistinct.sublist (List.drop_sublist _ _)
  have rooted := (positional.drop cut).rooted keptDistinct
  have keptLookup {x : Name} {v : VarState} (found : (vars.drop cut).find? (·.name == x) = some v) :
      env.lookup x = (locals ++ env).lookup x := by
    have name : v.name = x := by simpa using List.find?_some found
    exact name ▸ (kept v (List.mem_of_find?_eq_some found)).symm
  refine ⟨rooted, fun x v os ss m found access => ?_⟩
  obtain ⟨b, bound, o, member, here⟩ :=
    frame.origins x v os ss m (find_kept_scope varsDistinct found) access
  obtain ⟨w, foundOrigin, _⟩ := rooted x v os ss m false found access o member
  exact ⟨b, (keptLookup found).trans bound, o, member, here.congr (keptLookup foundOrigin)⟩

end MojoGrimoire.Soundness
