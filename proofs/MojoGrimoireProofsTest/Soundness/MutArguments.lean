import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarFunctions

/-!
Programs of scalar functions with `mut` parameters of type `Int` and
`Bool`. Each covered program parses into the fragment `ScalarFunctions`,
is source syntax, is accepted, and elaborates to itself but for the
ends of its values. The outcomes pin that a callee's writes through a
`mut` parameter reach the caller's variable, that an operand located
before a call that changes it is read once every operand is evaluated,
and that writes reach through a `mut` parameter passed on, in a
condition, a short-circuit operand and an assigned value. The rejections
pin the exclusivity of `mut` arguments, that a `read` parameter or a
literal cannot be passed `mut`, and that the variable must be initialized.
Every outcome is the reference compiler's.
-/

namespace MojoGrimoireTest.Soundness.MutArguments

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

/-- Whether the functions of the program the source parses to are all in
the fragment's grammar; `none` when it does not parse. -/
private def grammar (source : String) : Option Bool :=
  (parse source).toOption.map (·.funs.all scalarFun)

/-- The outcome of checking and running the source with the given fuel. -/
private def outcome (source : String) (fuel : Nat) : Option Outcome :=
  (parse source).toOption.map (MojoGrimoire.Interp.run · fuel)

private def incGet : String :=
  "def inc(mut x: Int):\n    x = x + 1\n\n\ndef get(mut x: Int) -> Int:\n" ++
  "    x = x * 2\n    return x\n\n\ndef main():\n    var a: Int = 1\n    inc(a)\n" ++
  "    print(a)\n    print(a + get(a), a)\n    var b: Int = 5\n" ++
  "    print(get(b) + b)\n"

private def aliased : String :=
  "def two(mut x: Int, mut y: Int):\n    x = y\n\n\ndef main():\n" ++
  "    var a: Int = 1\n    two(a, a)\n    print(a)\n"

private def mutRead : String :=
  "def two(mut x: Int, y: Int):\n    x = 5\n    x = y + 1\n\n\ndef main():\n" ++
  "    var a: Int = 1\n    two(a, a)\n    print(a)\n"

private def chain : String :=
  "def setb(mut b: Bool, v: Bool):\n    b = v\n\n\ndef chain(mut x: Int):\n" ++
  "    inc(x)\n    inc(x)\n\n\ndef inc(mut x: Int):\n    x = x + 1\n\n\n" ++
  "def main():\n    var a: Int = 1\n    chain(a)\n    print(a)\n" ++
  "    var c: Bool = False\n    setb(c, True)\n    print(c)\n"

private def readToMut : String :=
  "def inc(mut x: Int):\n    x = x + 1\n\n\ndef f(r: Int):\n    inc(r)\n\n\n" ++
  "def main():\n    f(1)\n"

private def literalToMut : String :=
  "def inc(mut x: Int):\n    x = x + 1\n\n\ndef main():\n    inc(3)\n"

private def mutVar : String :=
  "def two(mut x: Int, var y: Int):\n    x = 5\n    x = y + 1\n\n\ndef main():\n" ++
  "    var a: Int = 1\n    two(a, a)\n    print(a)\n"

private def uninit : String :=
  "def inc(mut x: Int):\n    x = x + 1\n\n\ndef main():\n    var a: Int\n" ++
  "    inc(a)\n    print(a)\n"

private def positions : String :=
  "def get(mut x: Int) -> Int:\n    x = x * 2\n    return x\n\n\n" ++
  "def two(mut x: Int, y: Int):\n    x = x + y\n\n\ndef main():\n" ++
  "    var a: Int = 1\n    two(a, get(a))\n    print(a)\n    a = get(a)\n" ++
  "    print(a)\n    var n: Int = 0\n    while get(n) < 5:\n        n = n + 1\n" ++
  "    print(n)\n    var c: Bool = False\n    var k: Int = 3\n" ++
  "    if c and get(k) > 0:\n        print(k)\n    print(k)\n" ++
  "    if True or get(k) > 0:\n        print(k)\n    if True and get(k) > 0:\n" ++
  "        print(k)\n"

private def lateRead : String :=
  "def get(mut x: Int) -> Int:\n    x = x * 2\n    return x\n\n\ndef main():\n" ++
  "    var a: Int = 1\n    print(get(a) + get(a), a)\n    var b: Int = 3\n" ++
  "    print(b, get(b), b)\n"

private def passOn : String :=
  "def keep(mut x: Int) -> Int:\n    return x\n\n\ndef r(y: Int) -> Int:\n" ++
  "    return y\n\n\ndef m(mut z: Int):\n    var w: Int = keep(z)\n" ++
  "    z = r(z) + w\n\n\ndef main():\n    var a: Int = 4\n    m(a)\n    print(a)\n"

#guard covered incGet
#guard covered mutRead
#guard covered chain
#guard covered mutVar
#guard covered positions
#guard covered lateRead
#guard covered passOn

-- A write through a `mut` parameter reaches the caller's variable; a
-- variable read late sees what a call among the later operands wrote.
#guard outcome incGet 1000 == some (.finished ["2", "8 4", "20"])
-- A `read` or `var` argument is copied before the callee writes the
-- variable it also gets `mut`: the write of 5 does not reach `y`.
#guard outcome mutRead 1000 == some (.finished ["2"])
#guard outcome mutVar 1000 == some (.finished ["2"])
-- A `mut` parameter passed on to another `mut` parameter, and a `Bool`.
#guard outcome chain 1000 == some (.finished ["3", "True"])
#guard outcome passOn 1000 == some (.finished ["8"])
-- Writes in an argument, an assigned value, a loop condition and a
-- short-circuit operand.
#guard outcome positions 1000 == some (.finished ["4", "8", "6", "3", "3", "6"])
#guard outcome lateRead 1000 == some (.finished ["6 4", "6 6 6"])

-- The same variable passed to two `mut` parameters, a `read` parameter or
-- a literal passed `mut`, and an uninitialized variable passed `mut` are
-- rejected; the first is in the grammar, so the rejection is the checker's.
#guard grammar aliased == some true
#guard rejection aliased == some (.argumentExclusivity (.var "a"))
#guard (rejection readToMut).any (· matches .immutablePlace _)
#guard (rejection literalToMut).any (· matches .immutablePlace _)
#guard (rejection uninit).any (· matches .uninitializedUse _)

end MojoGrimoireTest.Soundness.MutArguments
