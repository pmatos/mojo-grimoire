import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.Turns
import MojoGrimoire.Print.Type

/-!
Calls of a function value whose arguments, given by keyword, stand in another order than its
parameters (#1740).

`g(b=e1, a=e2)` runs `e1` before `e2`, and takes every later step in the order of the parameters, whether `g`
is a function or a variable that holds one. A variable has no declaration whose name could say so
(`turnedCallee`). So the call goes to a function that takes `g` and the arguments, and calls `g`. It is the one
method of a struct that the type of `g` names.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name of the method that calls a function value. -/
def calledInTurn : Name := "$call"

/-- The name of the struct whose method calls the values of the type `t`. -/
def turnedName (t : Ty) : Name := appliedName "TurnedCall" [Print.tyText t]

/-- The struct, named `s`, whose method calls a value of the function type `t`, with the parameters `ps` and the
result `r`: it hands on each argument as it takes it. -/
def turnedStruct (s : Name) (t : Ty) (ps : FnParams) (r : Ty) : StructDecl :=
  let given := (fnParamList ps.unraised).mapIdx fun i p => { p with name := s!"given{i}" }
  let passed := given.map fun p => match p.conv with
    | .owned | .deinit => Expr.transfer (.var p.name)
    | _ => .place (.var p.name)
  let call : Expr := .callValue t (.place (.var "called")) passed
  { name := s, fields := [], copying := .none, fieldwiseInit := false, init := none, deinit := none
    methods := [{ name := calledInTurn, params := ⟨.read, "called", t⟩ :: given, result := r, raises := Raising.ofFnTy t
                  body := [if r == .noneType then .expr call else .ret (some call)] }]
    statics := [calledInTurn] }

/-- The call of the function value `c` of the type `t` with the arguments `args` in the order of the text,
whose turns are `turns`. -/
def turnedValueCall (t : Ty) (c : Expr) (turns : List Nat) (args : List Expr) : Expr :=
  .call (boundCallee (turnedCallee (turnsAfter 1 turns) (methodCallee (turnedName t) calledInTurn))) (c :: args)

end MojoGrimoire.Parse
