import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Soundness.ScalarFunctions

/-!
Programs of scalar functions that take `Int` and `Bool` parameters, `read`
and `var`, and calls that pass them arguments: variables, literals,
operations and other calls. Each program parses into the fragment
`ScalarFunctions`, is source syntax, is accepted, and elaborates to
itself, so the soundness theorem covers it. The outcomes pin that a
`var` parameter is a copy the caller does not see changed, and the order
in which arguments run, which the reference compiler shares. An
assignment to a `read` parameter, an argument of the wrong type, a
missing argument and a `mut` parameter are outside the fragment's
accepted programs or outside the fragment.
-/

namespace MojoGrimoireTest.Soundness.Arguments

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

/-- Whether the functions of the program the source parses to are all in
the fragment's grammar; `none` when it does not parse. -/
private def grammar (source : String) : Option Bool :=
  (parse source).toOption.map (·.funs.all scalarFun)

/-- The outcome of checking and running the source with the given fuel. -/
private def outcome (source : String) (fuel : Nat) : Option Outcome :=
  (parse source).toOption.map (MojoGrimoire.Interp.run · fuel)

private def readArgs : String :=
  "def add(a: Int, b: Int) -> Int:\n    return a + b\n\n\ndef main():\n" ++
  "    var x: Int = 2\n    print(add(x, 3))\n"

private def varParam : String :=
  "def bump(var n: Int) -> Int:\n    n = n + 1\n    return n\n\n\ndef main():\n" ++
  "    var x: Int = 1\n    print(bump(x), x)\n"

private def nested : String :=
  "def add(a: Int, b: Int) -> Int:\n    return a + b\n\n\n" ++
  "def neg(a: Int) -> Int:\n    return -a\n\n\ndef main():\n" ++
  "    print(add(add(1, 2), neg(3)))\n"

private def pick : String :=
  "def pick(c: Bool, a: Int, b: Int) -> Int:\n    if c:\n        return a\n" ++
  "    return b\n\n\ndef main():\n" ++
  "    print(pick(True, 1, 2), pick(1 > 2, 1, 2))\n"

private def fib : String :=
  "def fib(n: Int) -> Int:\n    if n < 2:\n        return n\n" ++
  "    return fib(n - 1) + fib(n - 2)\n\n\ndef main():\n    print(fib(10))\n"

private def order : String :=
  "def show(n: Int) -> Int:\n    print(n)\n    return n\n\n\n" ++
  "def pair(a: Int, b: Int) -> Int:\n    return a * 10 + b\n\n\ndef main():\n" ++
  "    print(pair(show(1), show(2)))\n    show(5)\n"

private def twice : String :=
  "def twice(var n: Int) -> Int:\n    return n + n\n\n\n" ++
  "def same(a: Int) -> Int:\n    return a\n\n\ndef main():\n    var x: Int = 4\n" ++
  "    print(twice(x + 1), same(x), twice(x))\n"

private def mixed : String :=
  "def step(a: Int, var b: Int, c: Bool) -> Int:\n    if c:\n        b = b + a\n" ++
  "    return b\n\n\ndef main():\n    var x: Int = 3\n    var y: Int = 10\n" ++
  "    print(step(x, y, True), y, step(x, y, False))\n"

private def assignRead : String :=
  "def f(a: Int):\n    a = 1\n\n\ndef main():\n    f(2)\n"

private def badType : String :=
  "def add(a: Int, b: Int) -> Int:\n    return a + b\n\n\ndef main():\n" ++
  "    print(add(True, 1))\n"

private def arity : String :=
  "def add(a: Int, b: Int) -> Int:\n    return a + b\n\n\ndef main():\n" ++
  "    print(add(1))\n"

#guard covered readArgs
#guard covered varParam
#guard covered nested
#guard covered pick
#guard covered fib
#guard covered order
#guard covered twice
#guard covered mixed

-- A `var` parameter is the callee's own copy, and arguments run left to
-- right, each call with its effects, before the call they are passed to.
#guard outcome readArgs 1000 == some (.finished ["5"])
#guard outcome varParam 1000 == some (.finished ["2 1"])
#guard outcome nested 1000 == some (.finished ["0"])
#guard outcome pick 1000 == some (.finished ["1 2"])
#guard outcome fib 100000 == some (.finished ["55"])
#guard outcome order 1000 == some (.finished ["1", "2", "12", "5"])
#guard outcome twice 1000 == some (.finished ["10 4 8"])
#guard outcome mixed 1000 == some (.finished ["13 10 10"])

-- An assignment to a `read` parameter, an argument of another type and a
-- missing argument are rejected.
#guard (rejection assignRead).any (· matches .immutablePlace _)
#guard rejection badType == some (.typeMismatch .int .bool)
#guard (rejection arity).any (· matches .arityMismatch "add" 2 1)

-- A call of `len` with one argument, and the test of a struct by its
-- `__bool__` that inference makes, are outside the grammar; other calls
-- with scalar arguments are in it.
#guard grammar "def main():\n    var x: Int = 1\n    print(len(x))\n" == some false
#guard !scalarExpr (.call "len" [.place (.var "x")])
#guard !scalarExpr (.call "S.__bool__" [.int 1])
#guard scalarExpr (.call "f" [.int 1, .call "g" [.place (.var "x")]])

-- A `mut` parameter is outside the fragment.
#guard grammar "def inc(mut n: Int):\n    n = n + 1\n\ndef main():\n    var x: Int = 1\n    inc(x)\n" == some false

end MojoGrimoireTest.Soundness.Arguments
