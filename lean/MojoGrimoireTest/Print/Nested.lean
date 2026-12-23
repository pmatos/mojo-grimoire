import MojoGrimoire.Parse.Subset
import MojoGrimoire.Print.Source

/-!
Tests of the syntax of functions inside functions, capture lists and
`lambda` (#937): each program is read and printed back, and what is no such
form is a syntax error at its line. The programs of `tests/sweep/closures`
and `tests/sweep/closures-types` show that the compiler reads the same forms.
-/

namespace MojoGrimoireTest.Print.Nested

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Print

/-- Whether the program with the lines `ls` is printed as it is written, but
for the empty lines between declarations, and is read back as it was. -/
private def same (ls : List String) : Bool :=
  match parseLines ("\n".intercalate ls ++ "\n") with
  | .ok (p, _) => (p.print.splitOn "\n").filter (!·.isEmpty) == ls && p.roundTrips
  | .error _ => false

/-- The line of the syntax error in the program with the lines `ls`. -/
private def errorLine (ls : List String) : Option Nat :=
  match parseLines ("\n".intercalate ls ++ "\n") with
  | .ok _ => none
  | .error e => some e.line

/-- Whether the body `ls` of `main` is read and printed back. -/
private def body (ls : List String) : Bool := same ("def main():" :: ls.map ("    " ++ ·))

-- A plain function, with every part of a head.
#guard body ["def f():", "    print(1)", "f()"]
#guard body ["def f[n: Int, *, b: Bool = True](x: Int, /, mut y: Int, *, z: Int = 2) raises -> Int where n > 0:",
  "    return n + x", "print(1)"]
#guard body ["def f(xs: List[Int]) -> ref [xs] Int:", "    return xs[0]", "print(1)"]

-- Capture lists: a default, single variables, moves, and none.
#guard body ["var x = 1", "def f() {}:", "    pass", "def g() {imm}:", "    print(x)", "def h() raises {mut x} -> Int:",
  "    return x", "def k(a: Int) {var x^, ref, var^}:", "    print(x)"]

-- A function alone in an `else`, and one inside another.
#guard body ["if True:", "    pass", "else:", "    def f():", "        def g() {imm}:", "            print(1)",
  "        g()", "    f()"]
#guard body ["if True:", "    pass", "else:", "    def f():", "        print(1)"]

-- `lambda` in its places, with and without types.
#guard body ["var f = lambda (a: Int) -> Int: a + 1", "print((lambda (a: Int) -> Int: a + 1)(2))"]
#guard body ["var x = 1", "var f = lambda (a: Int, b: Int = 3) raises {imm x} -> Int: a + b"]
#guard body ["var x = 1", "var f = lambda () {mut x}: x = 2"]

-- A function type that is not `thin` is a trait.
#guard same ["def ap[F: def(Int) raises -> Int & Copyable](f: F):", "    pass", "def main():", "    pass"]

-- What is no such form.
#guard errorLine ["def main():", "    def f() {imm x mut y}:", "        pass"] == some 2
#guard errorLine ["def main():", "    def f() {x: Int}:", "        pass"] == some 2
#guard errorLine ["def main():", "    def f(x) {}:", "        pass"] == some 2
#guard errorLine ["def f() {}:", "    pass", "def main():", "    pass"] == some 1

/-- The line where the program with the lines `ls` leaves the subset by a
function inside a function. -/
private def nestedAt (ls : List String) : Option Nat :=
  match parseSubset ("\n".intercalate ls ++ "\n") with
  | .error (.outside o) => if o.message == outsideNested then some o.line else none
  | _ => none

#guard nestedAt ["def main():", "    if True:", "        def f():", "            pass"] == some 3
#guard nestedAt ["struct S:", "    def f(self):", "        def g():", "            pass", "def main():", "    pass"] == some 3
#guard nestedAt ["def main():", "    var f = lambda (): 1"] == some 2
#guard nestedAt ["def ap[F: def()](f: F):", "    pass", "def main():", "    pass"] == some 1
#guard nestedAt ["struct S:", "    def f(self):", "        pass", "def ap(f: def(def() thin) thin raises -> Int):",
  "    pass", "def main():", "    pass"] == none
#guard nestedAt ["struct S:", "    def lambda(self):", "        self.def()", "    def def(self):", "        pass",
  "def main():", "    pass"] == none

end MojoGrimoireTest.Print.Nested
