import MojoGrimoire.Core.Program

/-!
A naive reference evaluator of the scalar fragment, written only for the
tests (#294): `Int` and `Bool` variables, the operators, `print`, `if` and
`while`, in a `main` of its own. It shares no code with the model's
execution, so that the property that the two agree checks one against
the other. It wraps an `Int` through Lean's `Int64` and rounds `//` from
truncating division, where the model computes with `Int` and floors.
Each name of a generated program is fresh, so one flat list of variables
is enough: no name is reused once its block ends.
-/

namespace MojoGrimoireTest.Gen.Reference

open MojoGrimoire.Core

/-- A value of the scalar fragment. -/
inductive RVal where
  | int (k : Int64)
  | bool (b : Bool)
  deriving BEq

/-- How Mojo prints a value. -/
def RVal.show : RVal → String
  | .int k => toString k.toInt
  | .bool true => "True"
  | .bool false => "False"

/-- The quotient of `x` and `y` rounded toward negative infinity, from the
truncating one. -/
def floorDiv (x y : Int64) : Int64 :=
  let q := x / y
  if x % y != 0 && ((x < 0) != (y < 0)) then q - 1 else q

/-- The remainder of `floorDiv`, which has the sign of `y`. -/
def floorMod (x y : Int64) : Int64 := x - y * floorDiv x y

/-- The value of an operator on two values; `none` on a mismatch. -/
def binary (op : BinOp) : RVal → RVal → Option RVal
  | .int x, .int y => match op with
    | .add => some (.int (x + y))
    | .sub => some (.int (x - y))
    | .mul => some (.int (x * y))
    | .floorDiv => if y == 0 then some (.int 0) else some (.int (floorDiv x y))
    | .mod => if y == 0 then some (.int 0) else some (.int (floorMod x y))
    | .lt => some (.bool (x < y))
    | .le => some (.bool (x ≤ y))
    | .gt => some (.bool (x > y))
    | .ge => some (.bool (x ≥ y))
    | .eq => some (.bool (x == y))
    | .ne => some (.bool (x != y))
    | _ => none
  | .bool a, .bool b => match op with
    | .and => some (.bool (a && b))
    | .or => some (.bool (a || b))
    | .eq => some (.bool (a == b))
    | .ne => some (.bool (a != b))
    | _ => none
  | _, _ => none

/-- The variables and their values, the latest first. -/
abbrev REnv := List (Name × RVal)

/-- The value of an expression of the fragment; `none` outside it. An
`IntLiteral` is exact in Mojo, and the generated literals' operations fit
in 62 bits, so computing them in `Int64` gives the same value. `and` and
`or` evaluate both operands: no expression of the fragment fails. -/
def eval (env : REnv) : Expr → Option RVal
  | .int k => some (.int (Int64.ofInt k))
  | .bool b => some (.bool b)
  | .place (.var x) => env.lookup x
  | .unary .neg a => do
    let .int k ← eval env a | none
    pure (.int (-k))
  | .unary .not a => do
    let .bool b ← eval env a | none
    pure (.bool !b)
  | .binary op a b => do binary op (← eval env a) (← eval env b)
  | _ => none

/-- The line that `print` writes for its arguments. -/
def printLine (env : REnv) (args : List Expr) : Option String := do
  let vs ← args.mapM (eval env)
  pure (" ".intercalate (vs.map RVal.show))

/-- `env` with `x` bound to `v`, replacing its old value. -/
def bind (env : REnv) (x : Name) (v : RVal) : REnv := (x, v) :: env.filter (·.1 != x)

mutual
/-- Runs the statements `ss` with `fuel` steps of loops left, from the
variables `env` and the lines `out` printed so far, latest first. -/
def exec (fuel : Nat) (env : REnv) (out : List String) : List Stmt → Option (REnv × List String)
  | [] => some (env, out)
  | s :: rest => do
    let (env', out') ← step fuel env out s
    exec fuel env' out' rest
termination_by ss => (fuel, sizeOf ss)

/-- Runs one statement. -/
def step (fuel : Nat) (env : REnv) (out : List String) : Stmt → Option (REnv × List String)
  | .pass => some (env, out)
  | .decl _ _ none => some (env, out)
  | .decl x _ (some e) | .assign (.var x) e => do some (bind env x (← eval env e), out)
  | .print args => do some (env, (← printLine env args) :: out)
  | .ifElse c yes no => do
    match ← eval env c with
    | .bool true => exec fuel env out yes
    | .bool false => exec fuel env out no
    | _ => none
  | .whileLoop c body => loop fuel env out c body
  | _ => none
termination_by s => (fuel, sizeOf s)

/-- Runs `while c:` with the body `body`, at most `fuel` iterations. -/
def loop (fuel : Nat) (env : REnv) (out : List String) (c : Expr) (body : List Stmt) :
    Option (REnv × List String) :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    match ← eval env c with
    | .bool true =>
      let (env', out') ← exec fuel env out body
      loop fuel env' out' c body
    | .bool false => some (env, out)
    | _ => none
termination_by (fuel, 0)
end

/-- The lines that the program `prog` prints, when its `main` is in the
fragment and its loops take at most `fuel` iterations in all levels. -/
def runMain (prog : Program) (fuel : Nat := 10000) : Option (List String) := do
  let fd ← prog.funs.find? (·.name == "main")
  let (_, out) ← exec fuel [] [] fd.body
  pure out.reverse

end MojoGrimoireTest.Gen.Reference
