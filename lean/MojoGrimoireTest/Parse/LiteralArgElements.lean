import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the computed elements of a literal operand (#671). A literal
argument is built once the call reads its arguments, so its place
elements are read then, but its other elements are evaluated in turn, as
any operand is: what the later operands use lives through them, and the
places the literal reads die once it is built. Each output is the pinned
compiler's for the program, probed on the nightly 1.3.0.dev2026111905.
-/

namespace MojoGrimoireTest.Parse.LiteralArgElements

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `G` prints its number when destroyed,
`bump_g` increments it and `peek` reads it, each printing it. -/
private def pre : List String :=
  ["@fieldwise_init", "struct G(Movable):", "    var n: Int",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "    def get(self) -> Int:", "        print(\"get\", self.n)", "        return self.n",
   "@fieldwise_init", "struct H(Movable):", "    var z: Int",
   "    def m(self, a: Array[Int, 1], b: Int):", "        print(a[0], b)",
   "def bump_g(mut g: G) -> Int:", "    g.n += 1", "    print(\"bump\", g.n)", "    return g.n",
   "def peek(g: G) -> Int:", "    print(\"peek\", g.n)", "    return g.n",
   "def show(a: Array[Int, 1], b: Int):", "    print(a[0], b)",
   "def show2(b: Int, a: Array[Int, 1]):", "    print(b, a[0])",
   "def show3(a: Array[Int, 1], c: Array[Int, 1], b: Int):", "    print(a[0], c[0], b)",
   "def showp(a: Array[Int, 2], b: Int):", "    print(a[0], a[1], b)",
   "def sum1(a: Array[Int, 1], b: Int) -> Int:", "    return a[0] + b",
   "def take(var g: G):", "    show([g.n + 1], bump_g(g))", "    print(\"in take\")",
   "def ret(var g: G) -> Int:", "    return sum1([g.n + 1], bump_g(g))",
   "@fieldwise_init", "struct W(Movable):", "    var v: Int",
   "    def __getitem__(self, i: Int) -> Int:", "        print(\"getitem\", i)", "        return self.v",
   "    def __setitem__(mut self, i: Int, x: Int):", "        self.v = x"]

/-- Parses and runs the program of `pre` and a `main` whose body is `body`;
a syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match parse ("\n".intercalate (pre ++ "def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body : List String) (out : List String) : Bool :=
  runMain body == some (.finished out)

-- The element is evaluated before the later argument, and `g` lives
-- until the literal is built.
#guard prints ["var g = G(1)", "show([g.n + 1], peek(g))"] ["peek 1", "del 1", "2 1"]
#guard prints ["var g = G(1)", "show([g.n + 1], bump_g(g))"] ["bump 2", "del 2", "2 2"]
#guard prints ["var g = G(1)", "show([-g.n], bump_g(g))"] ["bump 2", "del 2", "-1 2"]
#guard prints ["var g = G(1)", "show([peek(g)], bump_g(g))"] ["peek 1", "bump 2", "del 2", "1 2"]
#guard prints ["var g = G(1)", "var k = 1", "show([g.n + k], bump_g(g))"]
  ["bump 2", "del 2", "2 2"]
#guard prints ["var g = G(1)", "show([g.get()], bump_g(g))"] ["get 1", "bump 2", "del 2", "1 2"]
-- A literal last, two literals, a place beside a computed element.
#guard prints ["var g = G(1)", "show2(bump_g(g), [g.n + 1])"] ["bump 2", "del 2", "2 3"]
#guard prints ["var g = G(1)", "show3([g.n + 1], [g.n + 2], bump_g(g))"]
  ["bump 2", "del 2", "2 3 2"]
#guard prints ["var g = G(1)", "showp([g.n, g.n + 1], bump_g(g))"] ["bump 2", "del 2", "2 2 2"]
-- What only the element uses dies once it is evaluated.
#guard prints ["var g = G(1)", "var g2 = G(10)", "show([g.n + g2.n], bump_g(g))"]
  ["del 10", "bump 2", "del 2", "11 2"]
-- A method call, a `var` parameter, a returned value and `print`.
#guard prints ["var g = G(1)", "var h = H(0)", "h.m([g.n + 1], bump_g(g))"]
  ["bump 2", "del 2", "2 2"]
#guard prints ["var g = G(1)", "take(g^)"] ["bump 2", "del 2", "2 2", "in take"]
#guard prints ["var g = G(1)", "print(ret(g^))"] ["bump 2", "del 2", "4"]
#guard prints ["var g = G(1)", "print([g.n + 1], bump_g(g))"] ["bump 2", "del 2", "[2] 2"]
#guard prints ["var g = G(1)", "print([g.n + 1], peek(g))"] ["peek 1", "del 1", "[2] 1"]

-- A late getter inside the literal is called once the call reads its
-- arguments. The explicit drops wait for that read too (#762).
#guard prints ["var g = G(1)", "var w = W(5)", "show([w[g.n]], bump_g(g))"]
  ["bump 2", "del 2", "getitem 2", "5 2"]
#guard prints ["var g = G(1)", "var w = W(5)", "show([w[peek(g)]], bump_g(g))"]
  ["peek 1", "bump 2", "del 2", "getitem 1", "5 2"]

#guard prints ["var g = G(1)", "var w = W(5)", "print([w[g.n]], bump_g(g))"]
  ["bump 2", "del 2", "getitem 2", "[5] 2"]

-- A literal passed to len loads its getters before the next print operand.
-- Check the explicit cleanup order as well as the pin's output (#762).
private def lengthLoads (literal result : String) : Bool :=
  let body := ["var g = G(1)", "var w = W(5)", "print(len(" ++ literal ++ "), bump_g(g))",
    "print(\"after\")"]
  let source := "\n".intercalate (pre ++ "def main():" :: body.map ("    " ++ ·))
  prints body ["getitem 1", "bump 2", "del 2", result, "after"] &&
    ((parse source).toOption.bind SourceProgram.ofCore?).any fun src =>
      (checkSource src).toOption.any fun ir => (checkElaborated ir).isOk

#guard lengthLoads "[w[g.n]]" "1 2"
#guard lengthLoads "[[w[g.n]]]" "1 2"
#guard lengthLoads "[0, w[g.n]]" "2 2"

end MojoGrimoireTest.Parse.LiteralArgElements
