import MojoGrimoire.Print.Source
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Elab.Program

/-!
Tests of the printer (#499): the text it writes for the forms whose
parentheses the grammar decides, and the round trip on each. The round trip
on every program of `tests/` is `MojoGrimoireSuite`'s.
-/

namespace MojoGrimoireTest.Print.Source

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Print MojoGrimoire.Elab

/-- The program whose lines are `ls`, as the parser reads it before
inference. -/
private def raw (ls : List String) : Option Program :=
  (parseRaw ("\n".intercalate ls)).toOption

/-- Whether the program whose lines are `ls` prints as exactly those lines,
and comes back from its text. -/
private def printsAs (ls : List String) : Bool :=
  match raw ls with
  | some p => p.print == "\n".intercalate ls ++ "\n" && p.roundTrips
  | none => false

/-- The text of `main` whose body is `body`, as the printer writes it. -/
private def mainText (body : List Stmt) : String :=
  ({ structs := [], funs := [⟨"main", [], .noneType, body, none, false⟩], order := [.func 0] } : Program).print

/-- Whether `main` whose body is `body` comes back from its text. -/
private def mainRoundTrips (body : List Stmt) : Bool :=
  ({ structs := [], funs := [⟨"main", [], .noneType, body, none, false⟩], order := [.func 0] } : Program).roundTrips

private def x : Expr := .place (.var "x")
private def y : Expr := .place (.var "y")

-- Arithmetic associates to the left, so a right operand of its own
-- precedence is parenthesized, and a left one is not.
#guard mainText [.print [.binary .sub (.binary .sub x y) x]] == "def main():\n    print(x - y - x)\n"
#guard mainText [.print [.binary .sub x (.binary .sub y x)]] == "def main():\n    print(x - (y - x))\n"
#guard mainText [.print [.binary .mul (.binary .add x y) x]] == "def main():\n    print((x + y) * x)\n"
-- Comparisons do not chain.
#guard mainText [.print [.binary .eq (.binary .lt x y) (.bool true)]] ==
  "def main():\n    print((x < y) == True)\n"
-- `not` binds looser than a comparison, and tighter than `and`.
#guard mainText [.print [.binary .lt (.unary .not x) y]] == "def main():\n    print((not x) < y)\n"
#guard mainText [.print [.unary .not (.binary .lt x y)]] == "def main():\n    print(not x < y)\n"
#guard mainText [.print [.unary .not (.binary .and x y)]] == "def main():\n    print(not (x and y))\n"
-- A negative literal is unary `-` on its magnitude.
#guard mainText [.print [.binary .mul (.int 2) (.int (-3))]] == "def main():\n    print(2 * -3)\n"
#guard mainText [.print [.unary .neg (.binary .add x y)]] == "def main():\n    print(-(x + y))\n"
-- `p^` before an operand would be XOR, so an operator's operand `p^` is
-- parenthesized.
#guard mainText [.print [.binary .add (.transfer (.var "x")) (.int 1)]] ==
  "def main():\n    print((x^) + 1)\n"
#guard mainText [.print [.transfer (.var "x")]] == "def main():\n    print(x^)\n"
-- A nested prefix and a statement beginning with inversion round trip.
#guard printsAs ["def main():", "    ~x", "    print(~(x + y), -~x, ~-y, ~~x, ~x * y)"]
-- The printer groups a leading `-` or `not`, and a string literal on a
-- line of its own would be a docstring.
#guard mainText [.expr (.unary .neg x)] == "def main():\n    (-x)\n"
#guard mainText [.expr (.binary .add (.int (-1)) x)] == "def main():\n    (-1 + x)\n"
#guard mainText [.expr (.unary .not x)] == "def main():\n    (not x)\n"
#guard mainText [.expr (.str "s")] == "def main():\n    (\"s\")\n"
#guard mainRoundTrips [.expr (.unary .neg x), .expr (.binary .add (.int (-1)) x),
  .expr (.unary .not x), .expr (.str "s"), .print [.binary .add (.transfer (.var "x")) (.int 1)],
  .print [.binary .lt (.unary .not x) y], .print [.binary .sub x (.binary .sub y x)],
  .print [.binary .eq (.binary .lt x y) (.bool true)]]

-- Statements, as the parser reads them.
#guard printsAs ["def main():", "    var x: Int = 1", "    var y = x", "    var z: List[Int]",
  "    var e = List[None]()", "    x += 1", "    x -= 1", "    x *= 2", "    _ = x",
  "    ref r = x", "    print(x, \"done\")", "    while x < 3:", "        x = x + 1",
  "        break", "    if x == 1:", "        pass", "    elif x == 2:", "        continue",
  "    else:", "        return"]
-- A `with`, with each kind of target; one with two managers is printed as
-- two, one in the other, which reads the same (#1821).
#guard printsAs ["def main():", "    with f(1):", "        pass", "    with c.d as x:", "        print(x)",
  "        return", "    with c^ as ref r:", "        r = 1", "    with xs[0] as var (a, (b, d)):", "        pass",
  "    with f(2) as s.k:", "        with g() as xs[i]:", "            pass", "        print(1)"]
#guard raw ["def main():", "    with f(1) as x, x as _, c:", "        print(x)"] ==
  raw ["def main():", "    with f(1) as x:", "        with x:", "            with c:", "                print(x)"]
-- A request for memory names its argument (#1822).
#guard printsAs ["from std.memory import alloc, dealloc, Layout", "", "def main():",
  "    var a = alloc[Int]({length=2})", "    var b = alloc(Layout[Int](count=3))", "    dealloc(a^)",
  "    dealloc(b^)"]
-- Calls, methods, copies, transfers of fields, lists and arrays.
#guard printsAs ["def f(xs: List[Int], mut a: Array[Int, 2], var s: S) -> Int:",
  "    var ys = List[Int](xs)", "    xs.append(s^.k)", "    var t = s^.copy()",
  "    return xs[0] + a[xs[1]] + len([1, 2])", "", "def g(ref s: S) -> ref [s] Int:", "    return s.k"]
-- Brackets on a variable named List or Array survive printing, with
-- the arguments of the call and with ordinary value indices (#232).
#guard printsAs ["def main():", "    var List = 5", "    var x = List[Int](missing)",
  "    var Array = 1", "    var y = Array[Int, 2]()", "    print(List[0], Array[0])"]
-- A struct, with its decorator, conformances, members in the order of the
-- text, and the `__init__` that a later one replaces.
#guard printsAs ["@fieldwise_init", "struct S(Copyable):", "    var k: Int",
  "    def m(self: S) -> Int:", "        return self.k", "    var j: Int",
  "    def __init__(out self: S, k: Int):", "        self.k = k", "        self.j = k",
  "    def __init__(out self: Self, j: Int):", "        self.k = j", "        self.j = j",
  "    def __deinit__(deinit self: S):", "        print(self.k)", "",
  "struct T(ImplicitlyCopyable):", "    pass", "", "struct U:", "    var u: Int"]
-- A read parameter named as a convention keeps its convention's keyword.
#guard printsAs ["def f(imm imm: Int, mut m: Int):", "    pass"]
#guard printsAs ["def f(imm mut: Int, imm out: Int, imm deinit: Int, imm imm: Int):", "    pass"]

#guard printsAs ["def f(imm read: Int, g: def(imm read: Int, imm mut: Int, imm mut) thin -> Int):",
  "    pass"]
#guard raw ["def f(g: def(mut: Int, var: Int, imm: Int, : Int) thin -> Int):", "    pass"] ==
  raw ["def f(g: def(mut Int, var Int, Int, Int) thin -> Int):", "    pass"]
#guard printsAs ["def f(g: def(mut Int, var Int, Int, Int) thin -> Int):", "    pass"]

-- A default method keeps its body beside a requirement of the same name.
#guard printsAs ["trait K:", "    def m(self: K):", "        ...", "    def m(self: K, n: Int):", "        print(n)"]

-- An operation of `Atomic` that a program calls by the name of the type.
#guard printsAs ["from std.atomic import Atomic", "", "def main():", "    var a = Atomic[Int](1)", "    print(Atomic[Int].load(a))"]

/-- A program whose last use of `s` is inside a call, so that elaboration
inserts a destruction. -/
private def dropped : Option Program :=
  (parse ("\n".intercalate ["struct S:", "    var k: Int", "    def __init__(out self, k: Int):",
    "        self.k = k", "def main():", "    var s = S(1)", "    print(s.k)"])).toOption

-- What elaboration inserts is outside the printer's domain.
#guard dropped.any (·.printable)
#guard dropped.any fun p => !(elabProgram p).printable

end MojoGrimoireTest.Print.Source
