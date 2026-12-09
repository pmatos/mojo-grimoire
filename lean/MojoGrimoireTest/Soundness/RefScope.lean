import MojoGrimoire.Soundness.RefScope
import MojoGrimoire.Soundness.ScalarFrame

/-!
Leaving a scope with references. The example takes the hypotheses of
`ScalarFrame.exit` and derives, from `MojoGrimoire.Soundness.RefScope`, that
the variables of the outer scope agree on their references and keep the
positional condition.
-/

namespace MojoGrimoireTest.Soundness.RefScope

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

example {prog : Program} {store : Array Value} {vars outer : List VarState} {new env : Env}
    (frame : ScalarFrame prog store vars (new ++ env)) (refs : RefFrame vars (new ++ env))
    (positional : PositionalRooted vars) (k : Nat)
    (names : (vars.drop k).map VarState.name = outer.map VarState.name)
    (start : (outer.map VarState.name).Perm (env.map Prod.fst)) :
    RefFrame (vars.drop k) env ∧ PositionalRooted (vars.drop k) :=
  ⟨refs.exit_positional positional k frame.distinct frame.envDistinct (names ▸ start), positional.drop k⟩

end MojoGrimoireTest.Soundness.RefScope
