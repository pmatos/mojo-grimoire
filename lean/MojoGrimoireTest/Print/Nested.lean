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

/-- Whether the body `ls` of `main` is read as the body `as` is. -/
private def readAs (ls as : List String) : Bool :=
  let main := fun (ls : List String) =>
    match parseLines ("\n".intercalate ("def main():" :: ls.map ("    " ++ ·)) ++ "\n") with
    | .ok (p, _) => some p.print
    | .error _ => none
  (main ls).isSome && main ls == main as && body as

-- Decorators, with arguments of each kind.
#guard body ["@always_inline", "@deprecated(\"use g\")", "def f():", "    print(1)", "f()"]
#guard body ["@inline(.never)", "def f() {imm}:", "    print(1)", "f()"]
#guard errorLine ["def main():", "    @no_inline", "    var x = 1"] == some 3

-- A plain function, with every part of a head.
#guard body ["def f():", "    print(1)", "f()"]
#guard body ["def f[n: Int, *, b: Bool = True](x: Int, /, mut y: Int, *, z: Int = 2) raises -> Int where n > 0:",
  "    return n + x", "print(1)"]
#guard body ["def f(xs: List[Int]) -> ref [xs] Int:", "    return xs[0]", "print(1)"]

-- A struct that leaves out its origins keeps the brackets that say so inside those of another type (#2509).
private def view : List String := ["struct V[o: ImmOrigin]:", "    var n: Int"]
#guard ["List[V[_]]", "Optional[V[_]]", "Dict[Int, V[_]]", "Tuple[Int, V[_]]", "Span[V[_], _]", "Pointer[V[_], _]", "List[List[V[_]]]"].all
  fun t => same (view ++ [s!"def f(x: {t}):", "    print(1)", "def main():", "    print(1)"])
#guard same (["comptime C = V[_]"] ++ view ++ ["def f(x: List[C]):", "    print(1)", "def main():", "    print(1)"])

-- Capture lists: a default, single variables, moves, and none.
#guard body ["var x = 1", "def f() {}:", "    pass", "def g() {imm}:", "    print(x)", "def h() raises {mut x} -> Int:",
  "    return x", "def k(a: Int) {var x^, ref, var^}:", "    print(x)"]

-- A function alone in an `else`, and one inside another.
#guard body ["if True:", "    pass", "else:", "    def f():", "        def g() {imm}:", "            print(1)",
  "        g()", "    f()"]
#guard body ["if True:", "    pass", "else:", "    def f():", "        print(1)"]

-- A parameter without a type is an error of the program, not of its form (#1600).
#guard body ["def f(x) {}:", "    pass"]

-- `lambda` in its places, with and without types.
#guard body ["var f = lambda (a: Int) -> Int: a + 1", "print((lambda (a: Int) -> Int: a + 1)(2))"]
#guard body ["var x = 1", "var f = lambda (a: Int, b: Int = 3) raises {imm x} -> Int: a + b"]

-- A function type that is not `thin` is a trait. What follows its result is a part of that (#2504,
-- `lambda-forms-types/fp_bound_and`), so other traits stand before it.
#guard same ["def ap[F: Copyable & def(Int) raises -> Int](f: F):", "    pass", "def main():", "    pass"]
#guard same ["def ap[F: def(Int) raises -> (Int & Copyable)](f: F):", "    pass", "def main():", "    pass"]

-- A list with an entry that names no variable, and a parameter with no type, are errors of the
-- types, so the program is read. Such a list is written as one with an entry that is no variable.
#guard body ["def f(x) {}:", "    pass"]
#guard readAs ["def f() {imm x mut y}:", "    pass"] ["def f() {imm len()}:", "    pass"]
#guard readAs ["def f() {x: Int}:", "    pass"] ["def f() {imm len()}:", "    pass"]
#guard readAs ["def f() {mut x, deinit y}:", "    pass"] ["def f() {imm len()}:", "    pass"]

-- What is no such form.
#guard errorLine ["def main():", "    def f() {imm x:", "        pass"] == some 2
#guard errorLine ["def main():", "    def f() {3}:", "        pass"] == some 2
#guard errorLine ["def f() {}:", "    pass", "def main():", "    pass"] == some 1
-- Decorators, on a plain function and on a closure.
#guard body ["var x = 1", "@inline(.always)", "@deprecated(\"old\")", "def f(a: Int) -> Int:", "    return a",
  "@no_inline", "def g() {imm x}:", "    print(x)", "g()"]
#guard body ["var x = 1", "@unavailable(\"no\")", "def f(n: Int) {imm} -> Int:", "    ...", "print(x)"]
#guard body ["@unavailable(\"no\")", "def f(n: Int) -> Int:", "    return n", "print(1)"]


end MojoGrimoireTest.Print.Nested
