import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of `fn`, which the compiler removed (#434). The pinned compiler fails
to parse a function or a method declared with `fn`, and `fn` where a
statement or an expression starts, with "'fn' has been removed; use 'def'
instead". The model gives a syntax error at that line, which the driver
reports with exit 3. A method named `fn`, called as `s.fn()`, runs, as in
the compiler.
-/

namespace MojoGrimoireTest.Parse.RemovedFn

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- Whether the program whose lines are `ls` is a syntax error at the line
`n`, for its `fn`. -/
private def removedAt (ls : List String) (n : Nat) : Bool :=
  match readLines ls with
  | .error e => e == .syntax ⟨n, "`fn` has been removed; use `def` instead"⟩
  | .ok _ => false

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match readLines ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

-- A free function, `main` itself, and one declared after `main`.
#guard removedAt ["fn g(n: Int) -> Int:", "    return n", "def main():", "    print(g(1))"] 1
#guard removedAt ["fn main():", "    print(1)"] 1
#guard removedAt ["def main():", "    print(g(1))", "fn g(n: Int) -> Int:", "    return n"] 3
#guard removedAt ["fn g(n: Int) raises -> Int:", "    return n", "def main():", "    print(g(1))"] 1
-- A method, an initializer and a destructor.
#guard removedAt ["@fieldwise_init", "struct S(Copyable):", "    var x: Int",
  "    fn get(self) -> Int:", "        return self.x",
  "def main():", "    var s = S(1)", "    print(s.get())"] 4
#guard removedAt ["struct S(Copyable):", "    var x: Int",
  "    fn __init__(out self, x: Int):", "        self.x = x",
  "def main():", "    var s = S(1)", "    print(s.x)"] 3
#guard removedAt ["@fieldwise_init", "struct S(Copyable):", "    var x: Int",
  "    fn __deinit__(deinit self):", "        print(1)",
  "def main():", "    var s = S(1)", "    print(s.x)"] 4
-- A nested function, and `fn` where an expression starts or as the name of
-- `var` or `ref`, which the compiler reads as an expression.
#guard removedAt ["def main():", "    fn h() -> Int:", "        return 2", "    print(h())"] 2
#guard removedAt ["def main():", "    var fn = 1", "    print(1)"] 2
#guard removedAt ["def main():", "    var fn: Int = 1", "    print(1)"] 2
#guard removedAt ["def main():", "    var x = 1", "    ref fn = x", "    print(1)"] 3
#guard removedAt ["def main():", "    var x = 1", "    if fn:", "        print(1)"] 3
#guard removedAt ["def main():", "    var x = 1", "    x = fn", "    print(x)"] 3
-- After a decorator, as the compiler's first error at line 2.
#guard removedAt ["@fieldwise_init", "fn g():", "    pass", "def main():", "    print(1)"] 2
-- A statement of `fn` alone, where the compiler's first error, at the
-- same line, is "expected function name".
#guard removedAt ["def main():", "    print(1)", "    fn"] 3
-- A syntax error before the `fn` comes first, as in the compiler.
#guard match readLines ["def main():", "    var x = )", "fn g(n: Int) -> Int:", "    return n"] with
  | .error (.syntax e) => e.line == 2
  | _ => false
-- A method may be named `fn`, as any keyword, and runs, as in the compiler.
#guard runLines ["@fieldwise_init", "struct S(Copyable):", "    var x: Int",
  "    def fn(self) -> Int:", "        return self.x",
  "def main():", "    var s = S(1)", "    print(s.fn())"] == some (.finished ["1"])

end MojoGrimoireTest.Parse.RemovedFn
