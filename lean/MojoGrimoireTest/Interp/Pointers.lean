import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of what programs with pointers do (#1822): places, offsets, functions, and
when the values behind pointers end. Each verdict is the pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Interp.Pointers

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program, as the driver does; a syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (before body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate (before ++ ["def main():"] ++ body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body out : List String) (before : List String := []) : Bool :=
  outcome before body == some (.finished out)

/-- A struct that prints when it is copied and destroyed. -/
private def value : List String :=
  ["struct T(ImplicitlyCopyable):",
   "    var n: Int",
   "    def __init__(out self, n: Int):",
   "        self.n = n",
   "    def __init__(out self, *, copy: Self):",
   "        print(\"copy\", copy.n)",
   "        self.n = copy.n + 100",
   "    def __deinit__(deinit self):",
   "        print(\"del\", self.n)"]

private def printsT (body out : List String) (before : List String := []) : Bool :=
  prints body out (value ++ before)

-- A pointer names the place of a value, which each use of `p[]` reads or changes.
#guard prints ["var x = 1", "var p = Pointer(to=x)", "p[] += 2", "x *= 5", "print(p[], x)"]
  ["15 15"]
#guard prints ["var s = String(\"ab\")", "var p = Pointer(to=s)", "p[] += \"c\"",
    "print(s, p[].byte_length(), p[] == \"abc\")"]
  ["abc 3 True"]
#guard prints ["var xs: List[List[Int]] = [[1], [2, 3]]", "var p = Pointer(to=xs[1])",
    "p[].append(4)", "var q = Pointer(to=p[][0])", "q[] = 9", "print(xs, len(p[]))"]
  ["[[1], [9, 3, 4]] 3"]
#guard prints ["var t = (1, String(\"b\"))", "var p = Pointer(to=t[1])", "p[] += \"c\"",
    "print(t[1])"]
  ["bc"]
#guard prints ["var x = 3", "var p = Pointer(to=x)", "var q = Pointer(to=p)", "q[][] = 5",
    "print(x, p[], q[][])"]
  ["5 5 5"]

-- Offsets lead from an element to another, and pointers compare by their places.
#guard prints ["var xs: List[Int] = [5, 6, 7]", "var p = Pointer(to=xs[0])",
    "var q = p.unsafe_offset(2)",
    "print(q[], p.unsafe_offset(1)[], p[1], q - p, p < q, p == q, p + 2 == q)"]
  ["7 6 6 2 True False True"]

-- One of two pointers may point to either place.
#guard prints ["var a = 1", "var b = 2", "var p = Pointer(to=a) if a > 1 else Pointer(to=b)",
    "p[] = 9", "print(a, b)", "p = Pointer(to=a)", "p[] = 8", "print(a, b)"]
  ["1 9", "8 9"]

-- A function takes a pointer of any origin, and may return one to its argument.
#guard prints ["var x = 4", "bump(Pointer(to=x))",
    "print(x, larger(Pointer(to=x), Pointer(to=x))[])"]
  ["5 5"]
  ["def bump[o: MutOrigin](p: Pointer[Int, o]):", "    p[] += 1",
    "def larger(p: ImmPointer[Int, _], q: ImmPointer[Int, _]) -> ImmPointer[Int, origin_of(p.origin, q.origin)]:", "    if p[] > q[]:", "        return p", "    return q"]
#guard prints ["var a: List[Int] = [1, 2]", "var p = first(a)", "p[] = 7", "print(a)"]
  ["[7, 2]"]
  ["def first(mut xs: List[Int]) -> Pointer[Int, origin_of(xs[0])]:",
    "    return Pointer(to=xs[0])"]

-- A value lives until the last use of a pointer to it, or of one that may point to it.
#guard printsT ["var a = T(1)", "var p = Pointer(to=a)", "print(\"x\")", "print(p[].n)",
    "print(\"end\")"]
  ["x", "1", "del 1", "end"]
#guard printsT ["var a = T(1)", "var p = Pointer(to=a)", "print(\"end\")"]
  ["del 1", "end"]
#guard printsT ["var a = T(1)", "var b = T(2)",
    "var p: Pointer[T, origin_of(a, b)] = Pointer(to=a)", "print(p[].n)", "print(\"end\")"]
  ["1", "del 2", "del 1", "end"]
#guard printsT ["var p = Pointer(to=T(3))", "print(p[].n)", "print(\"end\")"]
  ["3", "del 3", "end"]

-- An assignment through a pointer copies a value that the pointer may point to.
#guard printsT ["var b = T(2)", "var p = Pointer(to=b)", "p[] = b", "print(\"end\")"]
  ["copy 2", "del 2", "del 102", "end"]
#guard printsT ["var a = T(1)", "var b = T(2)", "var p = Pointer(to=a)", "p[] = b",
    "print(\"x\", a.n)"]
  ["del 1", "x 2", "del 2"]

-- A struct that holds a view reads and changes the elements in place, and dies
-- once the view is read from it for the last time.
#guard prints ["var a: List[Int] = [1, 2, 3]", "var v = V(a[1:])", "v.s[0] += 5", "a[2] = 9",
    "print(a, v.s[1], len(v.s))"]
  ["[1, 7, 9] 9 2"]
  ["@fieldwise_init", "struct V[o: MutOrigin]:", "    var s: Span[Int, Self.o]"]
#guard printsT ["var a: List[Int] = [1, 2]", "var v = V(Span(a))", "print(v.s[1], f())"]
  ["del 7", "f", "2 0"]
  ["def f() -> Int:", "    print(\"f\")", "    return 0", "struct V[o: Origin]:",
    "    var s: Span[Int, Self.o]", "    def __init__(out self, s: Span[Int, Self.o]):",
    "        self.s = s", "    def __deinit__(deinit self):", "        print(\"del\", 7)"]
#guard prints ["var a = String(\"abc\")", "var v = V(a)", "print(v.rest())"]
  ["bc"]
  ["@fieldwise_init", "struct V[o: ImmOrigin]:", "    var s: StringSpan[Self.o]",
    "    def rest(self) -> StringSpan[Self.o]:", "        return self.s[byte=1:]"]

-- What a pointer for a type parameter points to lives as long as the result.
#guard printsT ["var a = T(1)", "var v = g(Pointer(to=a))", "print(\"x\")", "print(v[].n)",
    "print(\"y\")"]
  ["x", "1", "del 1", "y"]
  ["def g[U: Copyable](x: U) -> U:", "    return x.copy()"]
#guard printsT ["var a = T(1)", "var b = B(Pointer(to=a))", "print(\"x\")", "print(b.x[].n)",
    "print(\"y\")"]
  ["x", "1", "del 1", "y"]
  ["@fieldwise_init", "struct B[U: Copyable & Deinitable](Copyable):", "    var x: Self.U"]

end MojoGrimoireTest.Interp.Pointers
