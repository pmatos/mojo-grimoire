import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Soundness.ScalarFunctions

/-!
Calls in programs of scalar functions whatever the callee's name: `len`
with one argument, which runs the standard library's `len` when the
program declares no function of that name, and a function named like the
test of a struct by its `__bool__`, `S.__bool__`. Each covered program is
in the fragment `ScalarFunctions`, is source syntax, is accepted, and
elaborates to itself, so the soundness theorem covers it. The parsed
programs' outcomes and rejections are the reference compiler's. No
source text declares a function named `S.__bool__`, so that program is
built by hand, and its outcome is the model's alone.
-/

namespace MojoGrimoireTest.Soundness.CallNames

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness

/-- Whether the program is in the fragment, source syntax, accepted, and
its own elaboration. -/
private def coveredProgram (p : Program) : Bool :=
  p.structs.isEmpty && p.funs.all scalarFun && p.funs.all FunDecl.sourceSyntax &&
    (checkProgram p matches .ok ()) && elabProgram p == p

/-- Whether the source parses to a covered program. -/
private def covered (source : String) : Bool :=
  match parse source with
  | .ok p => coveredProgram p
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

private def builtinLen : String :=
  "def g() -> Int:\n    print(9)\n    return 5\n\n\n" ++
  "def get(mut x: Int) -> Int:\n    x = x * 2\n    return x\n\n\n" ++
  "def main():\n    var x: Int = 3\n    len(x)\n" ++
  "    print(len(x), len(7), len(x + 1), len(g()))\n    var a: Int = 4\n" ++
  "    print(len(get(a)), a)\n    var n: Int = len(a) + len(a)\n    print(n)\n"

private def declaredLen : String :=
  "def len(mut x: Int) -> Int:\n    x = x + 10\n    return x\n\n\n" ++
  "def main():\n    var a: Int = 1\n    print(len(a), a)\n"

private def declaredLenTwo : String :=
  "def len(x: Int, y: Int) -> Int:\n    return x + y\n\n\ndef main():\n    print(len(1, 2))\n"

private def lenBool : String :=
  "def main():\n    var b: Bool = True\n    print(len(b))\n"

private def lenNone : String :=
  "def f():\n    pass\n\n\ndef main():\n    print(len(f()))\n"

private def lenVar : String :=
  "def main():\n    var len: Int = 3\n    print(len(len))\n"

#guard covered builtinLen
#guard covered declaredLen
#guard covered declaredLenTwo

-- The standard library's `len` of an `Int` is `1`, once its argument
-- runs; a function named `len` hides it.
#guard outcome builtinLen 1000 == some (.finished ["9", "1 1 1 1", "1 8", "2"])
#guard outcome declaredLen 1000 == some (.finished ["11 11"])
#guard outcome declaredLenTwo 1000 == some (.finished ["3"])

-- `len` of a `Bool` or of `None` is rejected, and so is a local `len`
-- called.
#guard rejection lenBool == some (.noMatchingInit .bool)
#guard rejection lenNone == some (.noMatchingInit .noneType)
#guard (rejection lenVar).any (· matches .missingMethod ..)

/-- A program whose function is named like the test of a struct by its
`__bool__`. With no struct, the call is an ordinary call, as an operand
of `not`, `and` and `or` too. -/
private def boolNamed : Program :=
  { structs := [], funs := [
    ⟨"S.__bool__", [⟨.read, "x", .int⟩], .bool,
      [.ret (some (.binary .gt (.place (.var "x")) (.int 0)))], none, false⟩,
    ⟨"main", [], .noneType,
      [.print [.call "S.__bool__" [.int 1], .unary .not (.call "S.__bool__" [.int 0]),
        .binary .and (.call "S.__bool__" [.int 1]) (.call "S.__bool__" [.int 0]),
        .binary .or (.call "S.__bool__" [.int 0]) (.call "S.__bool__" [.int 2])]], none, false⟩] }

#guard coveredProgram boolNamed
#guard runMain (elabProgram boolNamed) 1000 matches .finished ["True True False True"]

end MojoGrimoireTest.Soundness.CallNames
