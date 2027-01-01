import MojoGrimoire.Interp.String
import MojoGrimoire.Interp.DynamicCalls
import MojoGrimoire.Check.FnTypes

/-!
The call of a function value (#418). The callee is the call's first
operand, passed by value: an expression is evaluated first, and a place is
located first and read once the arguments are evaluated, as any operand
passed by value is. Then the call passes the arguments as the parameters
of the callee's type say. That type may take as `var` a parameter that
the function takes `read`, since a function's name converts to such a
type: the call then moves or copies the argument into a value of its own,
which the function reads and which is destroyed once it returns, the last
such argument first, before the call's other temporaries, as Mojo destroys
it at the end of the conversion's wrapper. A C function has no body in the
program (`callForeign`, #1907).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- For each parameter of a function type, `ps`, and of the function
called, `fs`, whether the call converts the argument: the type takes it
`var` and the function does not. -/
def thunkArgs : List Param → List Param → List Bool
  | p :: ps, f :: fs => (p.conv == .owned && f.conv != .owned) :: thunkArgs ps fs
  | _, _ => []

/-- The arguments `as`, each that the call converts (`thunk`) held in a
location of its own, which the function reads. -/
def convertArgs : List Bool → List Arg → EvalM (List Arg)
  | true :: ks, .value v :: as => do pure (.temp (← alloc v.narrow) :: (← convertArgs ks as))
  | _ :: ks, a :: as => do pure (a :: (← convertArgs ks as))
  | [], as => pure as
  | _, [] => pure []

/-- Destroys, the last argument first, the values of the arguments `as`
that the call converted (`thunk`), once the function returns. -/
def dropConverted (destroy : Value → EvalM Unit) : List Bool → List Arg → EvalM Unit
  | true :: ks, .temp r :: as => do dropConverted destroy ks as; destroyRef r destroy
  | _ :: ks, _ :: as => dropConverted destroy ks as
  | _, _ => pure ()

/-- Calls the value of `c`, of the function type `t`, with the arguments
`args`: `prepare` and `load` the operands for the given parameters, the
callee first, passed by value, `release` destroys what dies once the
operands are read, `call` calls a function, and `fin` ends the call given
its pending arguments, the value it gives and its arguments. -/
def callValueWith (prog : Program)
    (prepare : List Param → List Expr → EvalM (List Pending))
    (load : List Pending → EvalM (List Arg)) (release : EvalM Unit)
    (call : FunDecl → List Arg → (Result → List Arg → EvalM Unit) → EvalM Result)
    (destroy : Value → EvalM Unit) (fin : List Pending → EvalM Value → List Arg → EvalM Unit)
    (t : Ty) (c : Expr) (args : List Expr) : EvalM Result := do
  let .fn tps result _ := t | stuck "a call of a value with no function type"
  let params := (fnParamList tps).map standing
  let ps ← prepare (⟨.read, "%value", t⟩ :: params) (c :: args)
  let .value (.fn f) :: as ← load ps | stuck "a call of a value that is no function"
  if let some g := foreignFunction? f then
    let vs ← as.mapM (·.read)
    release
    let v ← callLibrary prog (call · · fun _ _ => pure ()) g (foreignFixed? f) result (params.map (·.ty)) vs
    fin ps.tail (pure v) as
    return .value v
  let some fd := findCallee prog f | stuck s!"unknown function {f}"
  let thunk := thunkArgs params (fd.params.filter (·.conv != .out))
  let as ← convertArgs thunk as
  release
  call fd as fun r as => do
    dropConverted destroy thunk as
    fin ps.tail (pure r.owned) as

end MojoGrimoire.Interp
