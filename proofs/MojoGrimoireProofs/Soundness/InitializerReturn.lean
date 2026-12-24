import MojoGrimoireProofs.Check.InitializerReturn
import MojoGrimoireProofs.Soundness.InitializerReplace
import MojoGrimoireProofs.Soundness.InitializerFlow

/-!
A return of a value replaces the receiver. The evaluation obligation
depends on the order of the replacement. The lifetime of the old
receiver, in either order, follows from the actual root end test.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- After a successful value check, evaluation at smaller fuel supplies
a whole replacement. The receiver may already have been cleared. -/
def ReplacementValue (prog : Program) (name : Name) (ps : List Param)
    (fresh : Bool) (paths : List Path) (e : Expr) : Prop :=
  ∀ ⦃store : Array Value⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄,
    InitializerInput prog name ps fresh paths rest loc val store →
    ∀ {fuel : Nat}, InitializerCalls prog name fuel →
    ∀ state : Machine, state.store =
        (if aliasesSelf [] e then store else store.setIfInBounds loc (clearedReceiver val)) →
      ∀ n < fuel, Executes (evalExpr prog n (receiverEnv name loc rest) e) state
        (fun w store => WholeValue prog (.struct name) w ∧ Overwrites rest state.store store)

variable {prog : Program} {fd : FunDecl} {name x : Name} {ps : List Param} {fresh : Bool}
    {s : Check.State} {v : VarState} {e : Expr}

end MojoGrimoire.Soundness
