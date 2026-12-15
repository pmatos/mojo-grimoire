import MojoGrimoire.Interp.Args

/-!
The inversion of a struct's test result, `not x` for a struct `x` whose
test gives a struct: its `__invert__`, called in place on a reference or
on a value the test made. The evaluation of expressions
(`MojoGrimoire.Interp.evalExpr`) supplies how a function is called and how
a value is destroyed.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- Calls struct `s`'s `__invert__`, by `call`, on reference `r`, read. -/
def invertStruct (prog : Program) (call : FunDecl → List Arg → EvalM Result) (s : Name)
    (r : Ref) : EvalM Value := do
  let some fd := (findStruct prog s).bind (findMethod · "__invert__")
    | stuck s!"a {s} with no __invert__"
  (← call fd [.place r]).read

/-- What `not` gives of a struct test's result `r`: its `__invert__`, read in
place or on the value `__bool__` made, which `destroy` destroys once the
call is done. -/
def invertedResult (prog : Program) (call : FunDecl → List Arg → EvalM Result)
    (destroy : Value → EvalM Unit) : Result → EvalM Value
  | .ref r => do
    match ← readRef r with
    | .struct s _ => invertStruct prog call s r
    | v => invertedValue v
  | .value v => match v with
    | .struct s _ => do
      let cell ← alloc v
      let w ← invertStruct prog call s cell
      destroyRef cell destroy true
      pure w
    | v => invertedValue v

end MojoGrimoire.Interp
