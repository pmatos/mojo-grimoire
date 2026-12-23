import MojoGrimoireProofs.Soundness.InitializerSource

/-!
Preservation for a fragment of a body, before the final receiver exit
test. A statement may change the receiver and ordinary scalar parameters.
Pending paths describe which parts need not yet have values. Readiness
at the end of a loop body implies readiness for another test.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The resulting receiver is ready at the outgoing pending paths.
The receiver update is separate from effects on ordinary parameters. -/
def InitializerPost (prog : Program) (name : Name) (paths : List Path)
    (rest : Env) (loc : Nat) (old : Array Value) (env : Env) (store : Array Value) : Prop :=
  env = receiverEnv name loc rest ∧ ∃ w, ReceiverPathReady prog (.struct name) paths w ∧
    Overwrites rest (old.setIfInBounds loc w) store

/-- Even at a join with pending paths, permission to end the receiver
means it is either entirely empty or a whole value. -/
def ReceiverSafe (prog : Program) (name : Name) (v : VarState) (w : Value) : Prop :=
  ReceiverMayEnd prog v → w.empty = true ∨ WholeValue prog (.struct name) w

/-- On fallthrough, the value at the receiver cell meets the lifetime
obligation of the outgoing record as well as its path obligations. -/
def InitializerReady (prog : Program) (name : Name) (v : VarState)
    (rest : Env) (loc : Nat) (old : Array Value) (env : Env) (store : Array Value) : Prop :=
  InitializerPost prog name v.uninit rest loc old env store ∧
    ∀ w, store[loc]? = some w → ReceiverSafe prog name v w

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool}
  {before after target : List Path} {rest env : Env} {loc : Nat} {val : Value}
  {old mid store : Array Value} {c : Expr} {yes no body : List Stmt} {live : Bool}

theorem InitializerPost.trans {env' : Env} (first : InitializerPost prog name after rest loc old env mid)
    (second : InitializerPost prog name target rest loc mid env' store) :
    InitializerPost prog name target rest loc old env' store := by
  obtain ⟨_, _, _, earlier⟩ := first
  obtain ⟨same, w, ready, later⟩ := second
  have prior := earlier.setReceiver loc w
  rw [Array.setIfInBounds_setIfInBounds] at prior
  exact ⟨same, w, ready, prior.trans later⟩

variable {v w z : VarState}

end MojoGrimoire.Soundness
