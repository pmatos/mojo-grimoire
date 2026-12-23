import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.RefOrigins
import MojoGrimoireProofs.Soundness.RefScalars

/-!
Reads and writes through a reference to an `Int`. The examples feed the
binding that running `ref r = x` gives (`execRef_var`) to the facts of
`MojoGrimoire.Soundness.RefScalars`, so that their premises are those a run
meets. The programs pin what a write through a reference does. The outputs
and the rejection are the reference compiler's (1.3.0.dev2026111905).
-/

namespace MojoGrimoireTest.Soundness.RefScalars

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse MojoGrimoire.Soundness

/-- Running `ref r = x` gives `withRef`. -/
example (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (execStmt prog fuel false [("x", plain)] (.refDecl "r" (.place (.var "x")))) m withRef :=
  execRef_var rfl prog fuel false "r" m

/-- `r` reads the cell of `x`. -/
example (prog : Program) (fuel : Nat) (m : Machine) (slot : m.store[0]? = some (.int 3)) :
    ScalarEvaluation prog fuel withRef m (.place (.var "r")) .int :=
  readRefVar (y := "x") (b := ⟨plain.ref, false, plain.ty, true⟩) (c := plain) rfl
    (.var (b := plain) rfl) rfl slot rfl (.int 3) prog fuel

/-- `r = 5` overwrites the cell of `x` with an `Int`. -/
example (prog : Program) (fuel : Nat) (m : Machine) (slot : m.store[0]? = some (.int 3)) :
    Executes (execStmt prog fuel false withRef (.assign (.var "r") (.int 5))) m (fun env' store =>
      env' = withRef ∧ ∃ mid w', Overwrites withRef m.store mid ∧ ScalarValue .int w' ∧
        store = mid.set! 0 w') :=
  execRefAssign (y := "x") (b := ⟨plain.ref, false, plain.ty, true⟩) (c := plain) rfl rfl
    (.var (b := plain) rfl) rfl rfl slot (.int 3) (fun _ _ => Gives.exec ⟨_, (ScalarValue.intLit 5).valueOf, fun _ => readInt ..⟩) false

end MojoGrimoireTest.Soundness.RefScalars
