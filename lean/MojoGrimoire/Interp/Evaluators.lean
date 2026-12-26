import MojoGrimoire.Interp.ListMethods

/-!
The functions of evaluation, as method calls and the initializers of structs take them:
evaluation passes its own, so that what they run stays inside its recursion.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The functions of evaluation that a method call and the initializers
use: locating a place, evaluating an expression, an operand and loading
it, calling a getter read late, destroying a value, dropping places,
calling a function with what to do once it returns, evaluating and
loading arguments, reading an iterable, what an argument takes (`argumentOf`), and the variables. -/
structure Evaluators where
  placeRef : Place → EvalM Ref
  expr : Expr → EvalM Value
  operand : Expr → EvalM Operand
  load : Operand → EvalM Value
  getter : GetterCall
  destroy : Value → EvalM Unit
  dropAll : List Place → EvalM Unit
  call : FunDecl → List Arg → (Result → List Arg → EvalM Unit) → (List Arg → EvalM Unit) → EvalM Result
  args : List Param → List Expr → EvalM (List Pending)
  loadArgs : List Pending → EvalM (List Arg)
  listArg : Expr → EvalM Value
  argument : Expr → Expr
  env : Env

/-- The evaluators of a run out of fuel: each stops it with `outOfFuel`. -/
def Evaluators.outOfFuel : Evaluators :=
  ⟨fun _ => fail .outOfFuel, fun _ => fail .outOfFuel, fun _ => fail .outOfFuel,
    fun _ => fail .outOfFuel, fun _ _ _ _ _ => fail .outOfFuel, fun _ => fail .outOfFuel,
    fun _ => fail .outOfFuel, fun _ _ _ _ => fail .outOfFuel, fun _ _ => fail .outOfFuel,
    fun _ => fail .outOfFuel, fun _ => fail .outOfFuel, id, []⟩

end MojoGrimoire.Interp
