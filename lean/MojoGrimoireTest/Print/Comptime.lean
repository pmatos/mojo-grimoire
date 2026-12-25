import MojoGrimoire.Parse.Subset
import MojoGrimoire.Print.Source

/-!
Tests of the syntax of compile-time code (#1814): each program is read and
printed back, and what is no such code is a syntax error at its line. The
programs of `tests/sweep/comptime*` and `tests/sweep/generic-structs` show
that the compiler reads the same forms.
-/

namespace MojoGrimoireTest.Print.Comptime

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Print

/-- Whether the program with the lines `ls` is printed as it is written, but
for the empty lines between declarations. -/
private def same (ls : List String) : Bool :=
  match parseLines ("\n".intercalate ls ++ "\n") with
  | .ok (p, _) => (p.print.splitOn "\n").filter (!·.isEmpty) == ls
  | .error _ => false

/-- The line of the syntax error in the program with the lines `ls`. -/
private def errorLine (ls : List String) : Option Nat :=
  match parseLines ("\n".intercalate ls ++ "\n") with
  | .ok _ => none
  | .error e => some e.line

-- Constants of the file, of a struct, of a trait and of a block.
#guard same ["comptime N = 3", "comptime L: Int = N + 1", "comptime T = List[Int]",
  "comptime Twice[n: Int] = 2 * n", "comptime a, b = (1, 2)", "def main():", "    comptime K = N",
  "    print(K)"]
#guard same ["trait K:", "    comptime N: Int", "    def m(self: K):", "        ...",
  "struct S(K):", "    comptime N: Int = 4", "    def m(self: S):", "        print(Self.N)",
  "def main():", "    print(S.N)"]

-- The claims of a constant with parameters stand before its type (#2052).
#guard same ["comptime Up[n: Int] where n > 0 = n + 1", "comptime Down[n: Int]: Int where n > 0 = n - 1",
  "def main():", "    print(Up[3], Down[3])"]

-- Parameters in brackets with their marks, defaults and claims.
#guard same ["def f[n: Int, *, b: Bool = True](x: Int) -> Int where n > 0:", "    return n + x",
  "def g[T: Copyable & Movable, //, n: Int](x: T):", "    print(n)",
  "def h[*ns: Int]():", "    print(1)",
  "struct Box[T: Copyable, n: Int = 2](Copyable):", "    var a: Self.T", "    var xs: Array[Int, n + 1]",
  "def main():", "    print(f[2, b=False](1))", "    g[n=3](4)", "    h[1, 2, 3]()"]

-- The text of an argument has one spelling.
#guard (parseLines "def main():\n    print(f[ 1+2 ,b = True ](1))\n").toOption.map ((·.1.print)) ==
  (parseLines "def main():\n    print(f[1 + 2, b=True](1))\n").toOption.map ((·.1.print))

-- The statements of compile time.
#guard same ["def main():", "    comptime if N > 2:", "        print(1)", "    elif N == 1:", "        print(2)",
  "    else:", "        print(3)", "    comptime for i in range(3):", "        print(i)",
  "    comptime assert N > 1, \"small\"", "    var x = comptime (f(3))", "    print(x)"]

-- The decorators of a constant stand before it, in a struct too.
#guard same ["@deprecated(\"old\")", "comptime N = 3", "struct S:", "    @stable", "    comptime N = 4",
  "    var x: Int", "def main():", "    print(N, S.N)"]

-- A constant needs its value, and brackets hold arguments alone.
#guard errorLine ["def main():", "    comptime N", "    print(1)"] == some 2
#guard errorLine ["def main():", "    print(1)", "    f[1, var](2)"] == some 3
#guard errorLine ["def f[n: Int(x: Int):", "    pass"] == some 1

-- An excluded construct of such a program is reported at the first line of
-- compile-time code.
#guard match parseSubset "def main():\n    print(1)\n    comptime D = range(3)\n    comptime if len(D) > 0:\n        print(2)\n" with
  | .error (.outside o) => o.line == 3
  | _ => false

end MojoGrimoireTest.Print.Comptime
