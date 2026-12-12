import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Soundness.ScalarFunctions

/-!
Programs of scalar functions that return. A function may return an `Int`
or a `Bool`, and a body may `return` with or without a value, also from
inside a branch or a loop. Each program parses into the fragment
`ScalarFunctions`, is source syntax, is accepted, and elaborates to
itself, so the soundness theorem covers it. A function with a result
whose end is reachable is rejected by the missing-return rule.
-/

namespace MojoGrimoireTest.Soundness.Returns

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness

/-- Whether the source parses to a program of the fragment that is source
syntax, accepted, and its own elaboration. -/
private def covered (source : String) : Bool :=
  match parse source with
  | .ok p => p.structs.isEmpty && p.funs.all scalarFun && p.funs.all FunDecl.sourceSyntax &&
      (checkProgram p matches .ok ()) && elabProgram p == p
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

private def intResult : String :=
  "def three() -> Int:\n    return 3\n\ndef main():\n    three()\n    print(1)\n"

private def boolBranches : String :=
  "def positive() -> Bool:\n    var x: Int = 1\n    if x > 0:\n        return True\n" ++
  "    else:\n        return False\n\ndef main():\n    positive()\n    print(2)\n"

private def returnLocal : String :=
  "def four() -> Int:\n    var y: Int = 4\n    y = y + 1\n    return y\n\n" ++
  "def main():\n    four()\n"

private def earlyExit : String :=
  "def main():\n    var x: Int = 0\n    while x < 5:\n        x = x + 1\n" ++
  "        if x == 3:\n            return\n        print(x)\n    print(9)\n"

private def returnInLoop : String :=
  "def first() -> Int:\n    var x: Int = 0\n    while x < 5:\n        x = x + 1\n" ++
  "        return x\n    return 0\n\ndef main():\n    first()\n"

private def returnInTrueLoop : String :=
  "def f() -> Int:\n    while True:\n        return 1\n\ndef main():\n    f()\n"

private def recursive : String :=
  "def down() -> Int:\n    down()\n    return 1\n\ndef main():\n    down()\n"

private def deadCode : String :=
  "def one() -> Int:\n    return 1\n    print(5)\n\ndef main():\n    one()\n"

-- A `return` with a value parses to `.ret (some e)`, and one without to `.ret none`.
#guard (parse intResult).toOption.any fun p =>
  p.funs.any fun fd => fd.result == .int && fd.body == [.ret (some (.int 3))]
#guard (parse earlyExit).toOption.any fun p =>
  p.funs.any fun fd => fd.body.any fun
    | .whileLoop _ body => body.any (· == .ifElse (.binary .eq (.place (.var "x")) (.int 3)) [.ret none] [])
    | _ => false

#guard covered intResult
#guard covered boolBranches
#guard covered returnLocal
#guard covered earlyExit
#guard covered returnInLoop
-- A literal true loop that returns cannot fall through (#265).
#guard covered returnInTrueLoop
#guard covered recursive
#guard covered deadCode

#guard outcome intResult 1000 == some (.finished ["1"])
#guard outcome boolBranches 1000 == some (.finished ["2"])
#guard outcome earlyExit 1000 == some (.finished ["1", "2"])
#guard outcome returnInTrueLoop 1000 == some (.finished [])
#guard outcome deadCode 1000 == some (.finished [])
#guard (outcome recursive 1000).any (· matches .failed .outOfFuel _)

-- A function with a result whose end is reachable is rejected, even when
-- every iteration of a loop would return.
#guard rejection "def f() -> Int:\n    var x: Int = 1\n\ndef main():\n    f()\n" ==
  some (.missingReturn "f")
#guard rejection "def f() -> Int:\n    while False:\n        return 1\n\ndef main():\n    f()\n" ==
  some (.missingReturn "f")
#guard rejection ("def f() -> Bool:\n    var x: Int = 1\n    if x > 0:\n        return True\n\n" ++
  "def main():\n    f()\n") == some (.missingReturn "f")
-- A value of the wrong type is rejected.
#guard rejection "def f() -> Int:\n    return True\n\ndef main():\n    f()\n" ==
  some (.typeMismatch .int .bool)
#guard rejection "def main():\n    return 1\n" == some (.typeMismatch .noneType .int)

end MojoGrimoireTest.Soundness.Returns
