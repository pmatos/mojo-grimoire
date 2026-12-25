import MojoGrimoire.Elab.ElaborateTree

/-!
The elaboration of a body as it was before #811, which finds the slots
live before each loop with `liveStmt` and so walks a loop's body again at
each enclosing loop, and the theorem that `elabBody`, which reads them
from the summaries of the body's liveness, gives the same statements. The
definition is `elabBody` before #811, word for word but its name; a later
change to `elabBody` makes the same change here.
-/

namespace MojoGrimoireTest.Elab.BodyLive

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

/-- Elaborates a function body. `params` are the slots the function owns on
entry, in the order they die; those the body never uses before it defines
them are dropped before it runs. Each owned slot is followed by its
assigned parts, and a part of a parameter the function does not own, such
as `self` in an initializer, is owned for its own destruction alone and
dies first. Those parts and the assigned parts of the parameters die with
the parameters, before a call's temporaries (#453). The slots the caller
reads (`Slots.kept`) are live once it ends; the locals die after them,
the last declared first. The assigned
parts `entry` of the parameters that hold a value on entry die before the
body runs when it replaces them before any use (#396). -/
def elabBodyLive (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place := []) : List Stmt :=
  let declared := union params (declaredBlock body).reverse
  let owned := declared.flatMap fun p => p :: sl.partsIn p
  let orphans := sl.parts.filter fun q =>
    !(declared.any fun p => (splitPlace p).1 == (splitPlace q).1)
  let owned := sl.result ++ orphans ++ owned
  let paramsAndParts := orphans ++ params.flatMap fun p => p :: sl.partsIn p
  let block := elabBlockLive ⟨prog, sl, owned, env, paramsAndParts, false, [], false, declaredAgain body, false⟩ body sl.kept
  drops owned (diff (params ++ entry) block.1) ++ block.2

/-- `elabBody` gives the statements that it gave before #811. -/
theorem elabBody_eq_live (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place) :
    elabBody prog sl env params body entry = elabBodyLive prog sl env params body entry :=
  elabBody_live prog sl env params body entry

end MojoGrimoireTest.Elab.BodyLive
