import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarFunctions

/-!
Programs of scalar functions that call functions inside expressions: as an
initializer, an assigned value, a condition, a printed value or a returned
value, and as an operand of arithmetic, a comparison, a negation or a
short-circuiting operator. Each of those programs parses into the
fragment `ScalarFunctions`, is source syntax, is accepted, and elaborates to
itself but for the ends of its values. The outcomes pin the order in
which the calls run, which the reference compiler shares. A call that passes
arguments to a function without parameters, a call of a variable, and a
printed `None` are rejected.

A program with scalar expressions on lines of their own is admitted by
the shared grammar. Its nested call still updates its `mut` argument.
-/

namespace MojoGrimoireTest.Soundness.CallOperands

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness

/-- Whether the source parses to a program of the fragment that is source
syntax, accepted, and
elaborated only by adding the ends of its values. -/
private def covered (source : String) : Bool :=
  match parse source with
  | .ok p => p.structs.isEmpty && p.funs.all scalarFun && p.funs.all FunDecl.sourceSyntax &&
      (checkProgram p matches .ok ()) && stripProgram (elabProgram p) == p
  | .error _ => false

/-- The error the checker rejects the source with, if it parses. -/
private def rejection (source : String) : Option CheckError :=
  match parse source with
  | .ok p => match checkProgram p with
    | .ok () => none
    | .error r => some r.error
  | .error _ => none

/-- The outcome of checking and running the source with the given fuel. -/
private def outcome (source : String) (fuel : Nat) : Option Outcome :=
  (parse source).toOption.map (MojoGrimoire.Interp.run · fuel)

private def arithmetic : String :=
  "def one() -> Int:\n    print(1)\n    return 1\n\ndef two() -> Int:\n    print(2)\n    return 2\n\n" ++
  "def main():\n    var x: Int = one() + two() * 10\n    print(x)\n"

private def shortCircuit : String :=
  "def t() -> Bool:\n    print(1)\n    return True\n\ndef f() -> Bool:\n    print(2)\n" ++
  "    return False\n\ndef main():\n    if f() and t():\n        print(3)\n" ++
  "    if t() or f():\n        print(4)\n"

private def printed : String :=
  "def five() -> Int:\n    return 5\n\ndef main():\n    print(five(), five() + 1)\n"

private def loopCondition : String :=
  "def inc() -> Int:\n    var y: Int = 1\n    return y\n\ndef main():\n    var x: Int = 0\n" ++
  "    while x < inc() + 2:\n        x = x + inc()\n    print(x)\n"

private def returnsNone : String :=
  "def nothing():\n    print(7)\n\ndef main():\n    return nothing()\n"

private def negated : String :=
  "def b() -> Bool:\n    return not True\n\ndef main():\n    print(not b())\n"

private def operands : String :=
  "def a() -> Int:\n    print(1)\n    return 1\n\ndef b() -> Int:\n    print(2)\n    return 2\n\n" ++
  "def main():\n    print(a() - b(), -a())\n"

private def initialized : String :=
  "def f() -> Int:\n    print(1)\n    return 4\n\ndef main():\n    var x: Int = f()\n    print(x)\n"

private def assigned : String :=
  "def f() -> Int:\n    print(1)\n    return 4\n\ndef main():\n    var x: Int = 0\n    x = f()\n" ++
  "    print(x)\n"

private def returnedSum : String :=
  "def f() -> Int:\n    return 4\n\ndef g() -> Int:\n    return f() + 1\n\ndef main():\n    print(g())\n"

private def bareCondition : String :=
  "def f() -> Bool:\n    print(1)\n    return True\n\ndef main():\n    if f():\n        print(2)\n" ++
  "    else:\n        print(3)\n"

private def bareLoop : String :=
  "def g() -> Bool:\n    print(1)\n    return False\n\ndef main():\n    while g():\n        print(2)\n" ++
  "    print(3)\n"

private def unbounded : String :=
  "def g() -> Int:\n    return -g()\n\ndef main():\n    print(g())\n"

-- A call inside an expression parses to a call with no arguments.
#guard (parse arithmetic).toOption.any fun p =>
  p.funs.any fun fd => fd.body.any (· == .decl "x" .int (some
    (.binary .add (.call "one" []) (.binary .mul (.call "two" []) (.int 10)))))

#guard covered arithmetic
#guard covered shortCircuit
#guard covered printed
#guard covered loopCondition
#guard covered returnsNone
#guard covered negated
#guard covered operands
#guard covered unbounded
#guard covered initialized
#guard covered assigned
#guard covered returnedSum
#guard covered bareCondition
#guard covered bareLoop

-- Operands run left to right, each call with its effects, before the
-- operation; a short-circuiting operator skips its right operand.
#guard outcome arithmetic 1000 == some (.finished ["1", "2", "21"])
#guard outcome shortCircuit 1000 == some (.finished ["2", "1", "4"])
#guard outcome printed 1000 == some (.finished ["5 6"])
#guard outcome loopCondition 1000 == some (.finished ["3"])
#guard outcome returnsNone 1000 == some (.finished ["7"])
#guard outcome negated 1000 == some (.finished ["True"])
#guard outcome operands 1000 == some (.finished ["1", "2", "1", "-1 -1"])
#guard outcome initialized 1000 == some (.finished ["1", "4"])
#guard outcome assigned 1000 == some (.finished ["1", "4"])
#guard outcome returnedSum 1000 == some (.finished ["5"])
#guard outcome bareCondition 1000 == some (.finished ["1", "2"])
#guard outcome bareLoop 1000 == some (.finished ["1", "3"])
#guard (outcome unbounded 1000).any (· matches .failed .outOfFuel _)

-- A printed `None`, a call of a variable, and a call with arguments of a
-- function without parameters are rejected.
#guard rejection "def nothing():\n    print(7)\n\ndef main():\n    print(nothing())\n" ==
  some (.notPrintable .noneType)
#guard rejection "def nothing():\n    print(7)\n\ndef main():\n    var x: Int = nothing()\n" ==
  some (.typeMismatch .int .noneType)
#guard rejection "def one() -> Int:\n    return 1\n\ndef main():\n    var one: Int = 2\n    print(one())\n" ==
  some (.missingMethod .int "__call__")
#guard (rejection "def add() -> Int:\n    return 1\n\ndef main():\n    var x: Int = add(1)\n").any
  (· matches .arityMismatch "add" 0 1)
#guard !covered "def add() -> Int:\n    return 1\n\ndef main():\n    var x: Int = add(1)\n"

private def expressionStatements : String :=
  "def bump(mut x: Int) -> Int:\n    x = x + 1\n    return x\n\n" ++
  "def main():\n    var i: Int = 0\n    i\n    i + bump(i)\n    -i\n    print(i)\n"

-- Expression statements widen the grammar while retaining the call's effect.
#guard (parse expressionStatements).toOption.any fun prog =>
  !prog.funs.all scalarFun && prog.funs.all FunDecl.sourceSyntax &&
    prog.funs.all (opFun prog) && stripProgram (elabProgram prog) == prog
#guard outcome expressionStatements 1000 == some (.finished ["1"])

end MojoGrimoireTest.Soundness.CallOperands
