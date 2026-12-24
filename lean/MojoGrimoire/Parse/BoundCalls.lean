import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Parse.InferFn
import MojoGrimoire.Parse.GenericArgs

/-!
Inference of a call whose arguments are bound (`boundCallee`, #1740): it
names one declaration and passes an argument for each of its parameters,
so that no overload is chosen and no default value is supplied.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A list of arguments has a positive size, for the termination of the
inference of a method call, whose receiver is read as a value. -/
theorem sizeOf_args_pos (args : List Expr) : 0 < sizeOf args := by
  cases args <;> simp +arith

/-- The bound call of `f`, a variable that holds a function, a struct or a
function, with the arguments that `argsFor` infers for its parameters. A generic
function takes its type arguments from the arguments in the order of its
parameters.
`typed` gives the arguments with their types, for a generic function. -/
def boundCall (prog : Program) (env : TyEnv) (f : Name) (typed : Thunk (List (Expr × Option Ty)))
    (argsFor : List Param → List Expr) : Expr × Option Ty :=
  if let some r := callableCall? prog argsFor (.place (.var f)) (env.lookup f) then r else
  let (ts, g) := calleeTurns f
  match if (inferredCallee prog g).isNone then none
    else env.genericCall prog g (inTurn ts typed.get) with
  | some (g, ps, r) => (.call (turnedCallee ts g) (argsFor (inText ts ps)), some r)
  | none =>
    let sig := (callSig prog f).toOption
    (.call f (argsFor (sig.elim [] (·.params))), sig.map (·.result))

/-- The bound call of the method `m` of the receiver `recv`, of type `t`,
which is a place or the value that a getter gives. -/
def boundMethod (prog : Program) (env : TyEnv) (recv : Expr × Option Ty) (m : Name)
    (typed : Thunk (List (Expr × Option Ty))) (argsFor : List Param → List Expr) : Expr × Option Ty :=
  let call := fun (n : Name) (args : List Expr) => match recv.1, recv.2 with
    | .place p, _ => Expr.method p n args
    | e, some (.struct s) => .call (methodCallee s n) (e :: args)
    | e, _ => .call n (e :: args)
  match (genericMethod prog recv.2 m).bind fun g => env.genericCall prog g typed.get with
  | some (g, ps, r) => (call g (argsFor ps), some r)
  | none =>
    let sig := recv.2.bind fun t => (methodSig prog t m typed.get.length).toOption
    (call m (argsFor (sig.elim [] (·.params))), sig.map (·.result))

end MojoGrimoire.Parse
