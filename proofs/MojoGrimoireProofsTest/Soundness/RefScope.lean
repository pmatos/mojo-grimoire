import MojoGrimoireProofs.Soundness.RefScope
import MojoGrimoireProofs.Soundness.ScalarFrame

/-!
Leaving a scope with references. The example takes the hypotheses of
`ScalarFrameAt.exit` and derives, from `MojoGrimoire.Soundness.RefScope` and
the agreement and positional condition that the frame carries, that the
variables of the outer scope agree on their references and keep the
positional condition.
-/

namespace MojoGrimoireTest.Soundness.RefScope

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

example {prog : Program} {store : Array Value} {vars outer : List VarState} {new env : Env}
    (frame : ScalarFrame prog store vars (new ++ env)) (k : Nat)
    (names : (vars.drop k).map VarState.name = outer.map VarState.name)
    (start : (outer.map VarState.name).Perm (env.map Prod.fst)) :
    RefFrame (vars.drop k) env ∧ PositionalRooted (vars.drop k) :=
  ⟨frame.refs.exit_positional frame.positional k frame.distinct frame.envDistinct (names ▸ start),
    frame.positional.drop k⟩

end MojoGrimoireTest.Soundness.RefScope
