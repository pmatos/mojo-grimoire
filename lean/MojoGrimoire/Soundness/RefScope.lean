import MojoGrimoire.Soundness.RefOrigins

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
parts are initialized keeps it (`PositionalRooted.aligned`). Step 2 of #37
will carry it in the shared frame and use `RefFrame.exit_positional` in
`ScalarFrame.exit`. So this module must not import `ScalarFrame`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp
open MojoGrimoire.Check.RefFacts MojoGrimoire.Check.TypeCleanup

/-- The origins of each reference in `vars`, newest first, start from
variables declared before the reference that are no references. -/
inductive PositionalRooted : List VarState → Prop where
  | nil : PositionalRooted []
  | cons {v : VarState} {vars : List VarState}
      (origins : ∀ os m sub tmp, v.access = .alias os m sub tmp → ∀ o ∈ os,
        ∃ w, vars.find? (·.name == (splitPlace o).1) = some w ∧ ¬ w.access matches .alias ..)
      (tail : PositionalRooted vars) : PositionalRooted (v :: vars)

/-- Where no variable is a reference, as at the start of a function, the
positional condition holds. -/
theorem PositionalRooted.start {vars : List VarState} (plain : ∀ v ∈ vars, ¬ v.access matches .alias ..) :
    PositionalRooted vars := by
  induction vars with
  | nil => exact .nil
  | cons v vars ih =>
    exact .cons (fun _ _ _ _ access => absurd (by rw [access]) (plain v List.mem_cons_self))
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
  | @cons v vars origins _ ih =>
    cases other with
    | nil => cases same
    | cons w tail =>
      simp only [Aligned, List.map_cons, List.cons.injEq, bindingKey, Prod.mk.injEq] at same
      obtain ⟨⟨_, _, access⟩, keys⟩ := same
      refine .cons (fun os m sub tmp alias o mem => ?_) (ih keys)
      obtain ⟨old, found, plain⟩ := origins os m sub tmp (access.trans alias) o mem
      obtain ⟨new, seen, _, retained⟩ := Aligned.find keys _ old found
      exact ⟨new, seen, by rw [retained]; exact plain⟩

/-- Dropping the newest variables keeps the positional condition. -/
theorem PositionalRooted.drop {vars : List VarState} (positional : PositionalRooted vars) (cut : Nat) :
    PositionalRooted (vars.drop cut) := by
  induction cut generalizing vars with
  | zero => exact positional
  | succ cut ih =>
    cases positional with
    | nil => exact .nil
    | cons _ rest => exact ih rest

/-- When the names are distinct, the positional condition gives that each
origin starts from a variable in scope that is no reference. -/
theorem PositionalRooted.rooted {vars : List VarState} (positional : PositionalRooted vars)
    (distinct : (vars.map VarState.name).Nodup) : Rooted vars := by
  induction positional with
  | nil =>
    intro x v os m sub tmp found
    cases found
  | @cons v vars origins _ ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    refine (ih tailDistinct).push (List.find?_eq_none.mpr fun w mem equal => fresh ?_) origins
    exact eq_of_beq equal ▸ List.mem_map_of_mem mem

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

/-- Leaving a nested scope keeps the agreement on references. The outer
variables, `vars.drop cut`, name the variables of the outer environment
`env`, and each reference among them is still bound at one of its
origins. -/
theorem RefFrame.exit_positional {vars : List VarState} {locals env : Env}
    (frame : RefFrame vars (locals ++ env)) (positional : PositionalRooted vars) (cut : Nat)
    (varsDistinct : (vars.map VarState.name).Nodup)
    (envDistinct : ((locals ++ env).map Prod.fst).Nodup)
    (surviving : ((vars.drop cut).map VarState.name).Perm (env.map Prod.fst)) :
    RefFrame (vars.drop cut) env := by
  have keptDistinct : ((vars.drop cut).map VarState.name).Nodup := by
    rw [List.map_drop]
    exact varsDistinct.sublist (List.drop_sublist _ _)
  have rooted := (positional.drop cut).rooted keptDistinct
  rw [List.map_append, List.nodup_append] at envDistinct
  have keptLookup {x : Name} {v : VarState} (found : (vars.drop cut).find? (·.name == x) = some v) :
      env.lookup x = (locals ++ env).lookup x := by
    have name : v.name = x := by simpa using List.find?_some found
    have inEnv : x ∈ env.map Prod.fst :=
      surviving.mem_iff.mp (name ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some found))
    have away : locals.lookup x = none := List.lookup_eq_none_iff.mpr fun b mem =>
      bne_iff_ne.mpr fun eq => envDistinct.2.2 _ (List.mem_map_of_mem mem) _ inEnv eq.symm
    rw [List.lookup_append, away, Option.none_or]
  refine ⟨rooted, fun x v os m sub found access => ?_⟩
  obtain ⟨b, bound, o, member, here⟩ :=
    frame.origins x v os m sub (find_kept_scope varsDistinct found) access
  obtain ⟨w, foundOrigin, _⟩ := rooted x v os m sub false found access o member
  exact ⟨b, (keptLookup found).trans bound, o, member, here.congr (keptLookup foundOrigin)⟩

end MojoGrimoire.Soundness
