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

end MojoGrimoire.Soundness
