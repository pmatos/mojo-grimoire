import MojoGrimoireProofs.Soundness.Runs
import MojoGrimoireProofs.Soundness.Destructor

/-!
The order of destruction, stated over the machines that the destructions
leave: the store and the lines printed, so that the order shows in what
destructors print as well as in what they write. Each way of destroying
several values destroys them one at a time, in the order of its list, each
from the machine that the one before it leaves (`InOrder`): the drops of an
operation (`dropAll`); what a call made, the last made first, once the
temporaries of the elements of `Int`s passed `mut` are written back
(`dropMade`); the drop statements of a block, each before the statements
that follow it; and the owned variables that a function still holds when
it returns (`destroyOwned`), in the reverse of the order in which its scope
lists them. A struct with no destructor destroys its fields in the order of
their declaration. One destruction takes the value out of its place first,
so the destructor runs from a machine in which the place holds nothing.
Since `RunsAs` describes no run that returns, a block is described up to
its first statement after the drops, by any description of the rest. Which
places these lists hold, and so the order in which values that die
together die, is a fact about elaboration (#35, step 8b).
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The runs of `act` on the items of a list, in the order of the list:
the first runs from the machine `m`, each later one from the machine that
the one before it leaves, and `post` holds of the machine that the last
one leaves. -/
def InOrder {α : Type} (act : α → EvalM Unit) : List α → Machine → (Machine → Prop) → Prop
  | [], m, post => post m
  | x :: xs, m, post => RunsAs (act x) m fun _ s => InOrder act xs s post

/-- A conditional destruction of a place that holds nothing destroys
nothing and changes nothing. -/
theorem destroyRef_skip {destroy : Value → EvalM Unit} {m : Machine} {r : Ref} {w : Value}
    (part : partAt m.store r = some w) (empty : w.empty = true) :
    ReadOnly (destroyRef r destroy (ifPresent := true)) m () := by
  intro depth
  left
  unfold destroyRef
  rw [runReadBind, inspectRun (m := {m with depth}) part]
  simp only [empty, Bool.and_self, ite_true]
  rfl

/-- One drop of an operation: the place `p` is located, and the value it
holds is taken out and destroyed. -/
def dropPlace (prog : Program) (fuel : Nat) (env : Env) (p : Place) : EvalM Unit := do
  destroyRef (← placeRef prog fuel env p) (destroy prog fuel)

/-- The destruction of one value that a call made: the temporary passed as
its `i`th argument, with `destroy`, or the hidden variable `p`, with
`drop`. -/
def dropMadeOne (destroy : Value → EvalM Unit) (drop : Place → EvalM Unit) (args : List Arg) :
    Made → EvalM Unit
  | .arg i => match args[i]? with
    | some (.temp r) => destroyRef r destroy
    | _ => pure ()
  | .hidden p => drop p

/-- The destruction that a drop statement makes, after the step it takes:
`drop p` drops `p` as an operation does, and `dropIfPresent p` locates `p`
and destroys what it holds, if it holds anything. -/
def dropStmtRun (prog : Program) (fuel : Nat) (env : Env) : Place × Bool → EvalM Unit
  | (p, false) => dropAll prog fuel env [p]
  | (p, true) => do destroyRef (← placeRef prog fuel env p) (destroy prog fuel) (ifPresent := true)

end MojoGrimoire.Soundness
