import MojoGrimoireProofs.Check.InitializerControl
import MojoGrimoireProofs.Check.KeepBlock
import MojoGrimoireProofs.Soundness.StructFragment
import MojoGrimoireProofs.Soundness.StructElab
import MojoGrimoireProofs.Soundness.InitializerAtom
import MojoGrimoireProofs.Soundness.InitializerWrite
import MojoGrimoireProofs.Check.InitializerAssign
import MojoGrimoireProofs.Soundness.ScalarAssignCheck
import MojoGrimoireProofs.Soundness.StructArgCheck
import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Soundness.CheckFunctions
import MojoGrimoireProofs.Soundness.InitializerConstruct
import MojoGrimoireProofs.Check.KeepProbes
import MojoGrimoireProofs.Check.KeepReads
import MojoGrimoireProofs.Check.ListMethods
import MojoGrimoireProofs.Soundness.ListIndexCheck
import MojoGrimoireProofs.Soundness.ScalarCallOperand
import MojoGrimoireProofs.Soundness.InitializerFrame
import MojoGrimoireProofs.Soundness.ListStore
import MojoGrimoireProofs.Soundness.StructReadCheck
import MojoGrimoireProofs.Soundness.InitializerEffectCheck

/-!
Scalar sources for initializer assignments and conditions. Their validation
derives a guarantee for every matching input store, so both arms of an
alternative and even the body of a loop that runs zero times can be
validated before any particular execution is considered.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Sources for a write to `self`. A struct construction is permitted
when the receiver is known to be empty. This makes the old target empty
even when it is a struct with storage for several fields. -/
inductive InitializerSource (prog : Program) (name : Name) (ps : List Param) : Bool → Expr → Ty → Prop where
  | atom {fresh e t} (a : InitializerAtom ps e t) : InitializerSource prog name ps fresh e t
  | read {fresh p t} (path : ReceiverField prog name p t) (scalar : t = .int ∨ t = .bool) :
      InitializerSource prog name ps fresh (.place p) t
  | effect {fresh e t} (fragment : OpFunctions prog)
      (ordinary : ∀ p ∈ ps, (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false)
      (expr : InitializerExpr prog name ps e) (scalar : t = .int ∨ t = .bool) :
      InitializerSource prog name ps fresh e t
  | construct {f args sd} (found : Check.Declares prog f sd)
      (noInit : sd.init = none) (fieldwise : sd.fieldwiseInit = true)
      (len : args.length = sd.fields.length)
      (each : ∀ a t, (a, t) ∈ args.zip (sd.fields.map (·.2)) → InitializerAtom ps a t) :
      InitializerSource prog name ps true (.call f args) (.struct f)

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool} {p : Place} {e : Expr}
  {t : Ty} {s last : Check.State} {receiver : VarState}

/-- The state before evaluating a source or entering a block. -/
structure InitializerInput (prog : Program) (name : Name) (ps : List Param)
    (fresh : Bool) (paths : List Path) (rest : Env) (loc : Nat) (val : Value) (store : Array Value) : Prop where
  cells : ParamCells prog ps store rest
  away : ∀ b ∈ rest, b.2.ref.loc ≠ loc
  slot : store[loc]? = some val
  ready : ReceiverPathReady prog (.struct name) paths val
  empty : fresh = true → val.empty = true

/-- All smaller evaluations yield a whole value and affect only
ordinary scalar parameters among the old cells. -/
def InitializerValueRuns (prog : Program) (name : Name) (ps : List Param) (fresh : Bool)
    (paths : List Path) (e : Expr) (t : Ty) : Prop :=
  ∀ ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄,
    InitializerInput prog name ps fresh paths rest loc val m.store →
    (val.empty = true ∨ t = .int ∨ t = .bool) ∧
    ∀ {fuel : Nat}, (OpFunctions prog → SafeCalls prog fuel) →
    ∀ n < fuel, Executes (evalExpr prog n (receiverEnv name loc rest) e) m
      (fun w store => WholeValue prog t w ∧ Overwrites rest m.store store)

end MojoGrimoire.Soundness
