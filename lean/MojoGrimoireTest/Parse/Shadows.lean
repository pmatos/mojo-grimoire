import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of declarations that shadow a variable of an enclosing block (#1017). A
`var` or `ref` in a nested block may take the name of an outer variable or
parameter: it is a new variable until the end of its block, which the parser
renames apart (`unshadow`). A redefinition in the same block, or at the top of
a body over a parameter, stays `duplicate`. The outputs are the pinned
nightly's.
-/

namespace MojoGrimoireTest.Parse.Shadows

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`; a syntax error gives
`none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parse ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def decls : List String := [
  "@fieldwise_init", "struct D(Movable):", "    var v: Int",
  "    def __del__(deinit self):", "        print(\"del\", self.v)"]

private def inMain (body : List String) : List String := "def main():" :: body.map ("    " ++ ·)

/-- Whether the program of `decls`, `pre` and the body `body` of `main`
prints `out`. -/
private def prints (pre body : List String) (out : List String) : Bool :=
  runLines (decls ++ pre ++ inMain body) == some (.finished out)

/-- Whether the program of `decls`, `pre` and the body `body` of `main` is
rejected with the error `e` in `d`. -/
private def rejectsIn (d : Name) (pre body : List String) (e : CheckError) : Bool :=
  runLines (decls ++ pre ++ inMain body) == some (.rejected ⟨d, e⟩)

-- A name that only an enclosing block declares takes a fresh name; one
-- that the block itself declares, or nothing declares, keeps its own.
#guard Scopes.declare [[], [("x", "x")]] 0 "x" shadowName ==
  ("x$shadow0", [[("x", "x$shadow0")], [("x", "x")]], 1)
#guard (Scopes.declare [[("x", "x")]] 0 "x" shadowName).1 == "x"
#guard (Scopes.declare [[("x", "x$shadow0")], [("x", "x")]] 1 "x" shadowName).1 == "x$shadow0"
#guard (Scopes.declare [[], [("y", "y")]] 0 "x" shadowName).1 == "x"
#guard (Scopes.declare [[], [("x", "x")]] 0 "x" fun x _ => x).1 == "x"
#guard Scopes.resolve [[("x", "x$shadow1")], [("x", "x$shadow0")], [("x", "x")]] "x" == "x$shadow1"
#guard Scopes.resolve [[], [("y", "y")]] "x" == "x"

-- The initializer reads the outer variable; the inner one ends with its
-- block, and the outer keeps its value.
#guard (bodyUnshadow [] [.decl "x" .int (some (.int 1)),
    .ifElse (.bool true) [.decl "x" .int (some (.place (.var "x"))), .print [.place (.var "x")]] [],
    .print [.place (.var "x")]]) ==
  [.decl "x" .int (some (.int 1)),
    .ifElse (.bool true) [.decl "x$shadow0" .int (some (.place (.var "x"))),
      .print [.place (.var "x$shadow0")]] [],
    .print [.place (.var "x")]]

-- `print` is the call of a shadowing variable of that name.
#guard (bodyUnshadow ["print"] [.ifElse (.bool true) [.decl "print" .int (some (.int 5)),
    .print [.int 3]] []]) ==
  [.ifElse (.bool true) [.decl "print$shadow0" .int (some (.int 5)),
    .expr (.call "print$shadow0" [.int 3])] []]

#guard prints [] ["var x = 1", "if x > 0:", "    print(\"pre\", x)", "    var x = x + 1",
  "    print(\"in\", x)", "print(\"out\", x)"] ["pre 1", "in 2", "out 1"]
#guard prints [] ["var x = 1", "if True:", "    x = 3", "    var x = 2", "    print(\"in\", x)",
  "print(\"out\", x)"] ["in 2", "out 3"]
#guard prints [] ["var x = 1", "var y = 5", "ref r = x", "if True:", "    ref r = y",
  "    print(\"in\", r)", "print(\"out\", r)"] ["in 5", "out 1"]
#guard prints ["def f(x: Int):", "    if True:", "        var x = 2", "        print(\"in\", x)",
  "    print(\"out\", x)"] ["f(1)"] ["in 2", "out 1"]
-- Each variable dies after its own last use.
#guard prints [] ["var x = D(1)", "if True:", "    var x = D(2)", "    print(\"in\", x.v)",
  "    print(\"after-in\")", "print(\"out\", x.v)"]
  ["in 2", "del 2", "after-in", "out 1", "del 1"]
#guard prints [] ["var x = D(1)", "var i = 0", "while i < 2:", "    print(\"o\", x.v)",
  "    var x = D(10 + i)", "    print(\"i\", x.v)", "    i += 1", "print(\"end\")"]
  ["o 1", "i 10", "del 10", "o 1", "i 11", "del 11", "del 1", "end"]

-- A redefinition in one block, or over a parameter at the top of a body.
#guard rejectsIn "main" [] ["var x = 1", "var x = 2", "print(x)"] (.duplicate "x")
#guard rejectsIn "main" [] ["var x = 1", "if True:", "    var x = 2", "    var x = 3", "    print(x)"]
  (.duplicate "x$shadow0")
#guard rejectsIn "f" ["def f(x: Int):", "    var x = 2", "    print(x)"] ["f(1)"] (.duplicate "x")

-- The mutable shadow selects the forward operator. Report that call
-- when it raises, at the statement containing the call.
#guard
  let source := "\n".intercalate [
    "@fieldwise_init", "struct B(Copyable):", "    var n: Int",
    "    def __radd__(self, a: A) -> Int:", "        return self.n + a.n",
    "@fieldwise_init", "struct A(Copyable):", "    var n: Int",
    "    def __add__(mut self, b: B) raises -> Int:", "        return self.n + b.n",
    "def use(a: A, b: B, take_shadow: Bool) -> Int:", "    if take_shadow:",
    "        var a = A(10)", "        return a + b", "    return 0",
    "def main():", "    print(use(A(1), B(2), True))"]
  match parseSubset source with
  | .ok prog => run prog 1000 == .rejected ⟨"use", .raisingCall⟩
  | _ => false

-- An origin inside a type of the library names the variable of the loop (#2506).
#guard prints [] ["var x = 10", "var xs = [1, 2]", "for ref x in xs:",
  "    var p: Optional[Pointer[Int, origin_of(x)]] = Pointer(to=x)", "    p.value()[] += 1", "print(xs, x)"]
  ["[2, 3] 10"]

end MojoGrimoireTest.Parse.Shadows
