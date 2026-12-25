import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of what an iterator keeps alive, and of what a loop does with its elements (#1825). Each
expected outcome is the compiler's (the pinned nightly), as `tests/sweep/iterator-deaths/` and
`tests/sweep/iterator-values/` record it. A name such as `br_h3` is that of the recorded program.
-/

namespace MojoGrimoireTest.Parse.IteratorDeaths

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What the program of the lines `body` does after a struct `T` that prints its copies, moves and end;
`none` when it is not read. A copy has 100 more than its original. -/
private def ran (body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate (["from std.itertools import cycle, product, take",
    "struct T(Copyable, Movable):", "    var n: Int",
    "    def __init__(out self, n: Int):", "        self.n = n",
    "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 100", "        print(\"copy\", copy.n, end=\" \")",
    "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n", "        print(\"move\", move.n, end=\" \")",
    "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
    "def mk(a: Int, n: Int = 2) -> List[T]:", "    var xs = List[T](capacity=n)", "    for i in range(n):",
    "        xs.append(T(a + i))", "    print()", "    print(\"--\")", "    return xs^"] ++ body)) with
  | .ok prog => some (run prog 1000000)
  | .error _ => none

/-- What such a program prints. -/
private def printed (body : List String) : Option (List String) :=
  match ran body with
  | some (.finished ls) => some ls
  | _ => none

/-- The error that rejects it. -/
private def rejection (body : List String) : Option CheckError :=
  match ran body with
  | some (.rejected r) => some r.error
  | _ => none

-- To make an iterator ends no reference to an element, and to ask it for one does (`rf_n1`, `rf_n2`, `rf_u2`).
#guard printed ["def main() raises:", "    var xs: List[Int] = [3, 1]", "    ref a = xs[0]", "    var it = enumerate(xs)", "    print(a)", "    print(next(it)[1])"] ==
  some ["3", "3"]
#guard rejection ["def main() raises:", "    var xs: List[Int] = [3, 1]", "    ref a = xs[0]", "    var it = enumerate(xs)", "    print(next(it)[1])", "    print(a)"] matches some (.invalidatedReference ..)
#guard rejection ["def main() raises:", "    var d: Dict[Int, Int] = {3: 1}", "    var it = d.keys()", "    ref a = d[3]", "    var jt = it", "    print(a)",
  "    for x in it: print(x)", "    print(a)"] matches some (.invalidatedReference ..)

-- A function that is given one place twice only reads it, and an iterator made in between is another (`rf_m7`, `rf_m1`, `zs_e5`).
#guard printed ["def main() raises:", "    var ts = [1, 2]", "    ref a = ts[0]", "    var it = product(ts, ts)",
  "    print(next(it)[0])", "    print(a)"] ==
  some ["1", "1"]
#guard rejection ["def main() raises:", "    var ts = [1, 2]",
  "    for t in product(take(ts, 1), product(ts, ts)): print(t[0])"] matches some (.argumentExclusivity ..)
#guard rejection ["def main() raises:", "    var xs = [1, 2, 3, 4]", "    for i in range(1):", "        for a, b in zip(xs[0:2], xs[1:3]): print(a, b)"] matches some (.argumentExclusivity ..)

-- A list that a loop only counts dies before the first round, but not under the name `_` (`fr_a7`, `fr_d8`, `fr_d10`).
#guard printed ["def f(var xs: List[T]):", "    for p in xs: print(\"body\")", "    print(\"end\")", "def main() raises:", "    f(mk(1))"] ==
  some ["move 1 move 2 ", "--", "del 1", "del 2", "body", "body", "end"]
#guard printed ["def main() raises:", "    var xs = mk(1)", "    for p in xs:", "        print(\"body\")", "        xs = mk(5)", "    print(\"end\")"] ==
  some ["move 1 move 2 ", "--", "del 1", "del 2", "body", "move 5 move 6 ", "--", "del 5", "del 6", "body", "move 5 move 6 ", "--", "del 5", "del 6", "end"]
#guard printed ["def main() raises:", "    var xs = mk(1)", "    for _ in xs:", "        print(\"body\")", "    print(\"end\")"] ==
  some ["move 1 move 2 ", "--", "body", "body", "del 1", "del 2", "end"]

-- A loop of one round lets go of its iterator before the body (`br_h3`, `br_h8`, `br_k7`, `br_k1`).
#guard printed ["def main() raises:", "    var a: List[T] = [T(1)]", "    var b: List[T] = [T(2)]", "    print(\"s\")", "    for x, y in product(a^, b):",
  "        print(x.n, y.n)", "        break", "    print(\"end\")"] ==
  some ["move 1 move 2 s", "copy 1 move 101 move 101 copy 2 move 102 copy 101 move 201 move 102 del 101", "del 2", "del 1", "201 102", "del 201",
  "del 102", "end"]
#guard printed ["def main() raises:", "    for x in zip(mk(1), mk(4)): print(x[0].n); break"] ==
  some ["move 1 move 2 ", "--", "move 4 move 5 ", "--", "move 1 move 1 move 1 move 1 move 4 move 4 move 4 move 4 move 1 move 4 del 2", "del 5", "1",
  "del 1", "del 4"]
#guard printed ["def main() raises:", "    var it = iter(mk(1, 2))", "    for x in it^: print(\"b\"); break"] ==
  some ["move 1 move 2 ", "--", "move 1 del 2", "move 1 del 1", "b"]
#guard printed ["def main() raises:", "    var it = cycle(mk(1, 2))", "    for x in it^:", "        print(x.n)", "        if x.n > 0: break"] ==
  some ["move 1 move 2 ", "--", "copy 1 move 101 move 101 101", "del 101", "del 1", "del 2"]

-- A pattern takes the tuple of a round apart when no part is a plain name (`pa_f1`, `pa_f3`, `pa_e5`).
#guard printed ["def main() raises:", "    for var x, var y in zip(mk(1, 1), mk(3, 1)): print(x.n, y.n)"] ==
  some ["move 1 ", "--", "move 3 ", "--", "move 1 move 1 move 1 move 1 move 3 move 3 move 3 move 3 move 1 move 3 move 1 move 3 1 3", "del 3", "del 1"]
#guard printed ["def main() raises:", "    for (x, y), var z in zip(zip(mk(1, 1), mk(3, 1)), mk(5, 1)): print(x.n, y.n, z.n)"] ==
  some ["move 1 ", "--", "move 3 ", "--", "move 5 ", "--",
  "move 1 move 1 move 1 move 1 move 3 move 3 move 3 move 3 move 1 move 3 move 1 move 3 move 1 move 3 move 1 move 3 move 5 move 5 move 5 move 5 move 1 move 3 move 5 move 1 move 3 move 5 move 5 1 3 5",
  "del 1", "del 3", "del 5"]
#guard rejection ["def main() raises:", "    for (i, var x), y in zip(enumerate(mk(1, 1)), mk(3, 1)): print(x.n, y.n)"] matches some (.implicitCopy ..)

-- The result of a call that may raise moves once more when nothing uses it, and dies after the arguments (`ra_z1`, `ra_z2`, `ra_p1`, `ra_v4`).
#guard printed ["def f(n: Int) raises -> T: return T(n)", "def main() raises:", "    var p = f(1)", "    print(\"end\")"] ==
  some ["move 1 del 1", "end"]
#guard printed ["def f(n: Int) raises -> T: return T(n)", "def main() raises:", "    var p = f(1)", "    print(\"end\")", "    print(p.n)"] ==
  some ["end", "1", "del 1"]
#guard printed ["def g(t: T) raises -> T: return T(t.n+1)", "def main() raises:", "    g(T(1))", "    print(\"end\")"] ==
  some ["del 1", "del 2", "end"]
#guard printed ["def g(t: T, u: T) raises -> T: return T(t.n+1)", "def h(t: T) raises -> T: return T(t.n+10)", "def main() raises:", "    var a = T(1)",
  "    g(a, h(T(4)))", "    print(\"end\")"] ==
  some ["del 4", "del 14", "del 1", "del 2", "end"]

-- A function takes an `Optional` itself, and copies it once all arguments are there (`op_o1`, `op_o9`).
#guard printed ["def main() raises:", "    var o = Optional(T(1))", "    print(\"made\")", "    for i, x in enumerate(o): print(i, x.n)"] ==
  some ["move 1 made", "copy 1 move 101 move 101 move 101 del 1", "move 101 move 101 move 101 move 101 move 101 0 101", "del 101"]
#guard printed ["def main() raises:", "    var o = Optional(T(1))", "    var p = Optional(T(2))", "    print(\"made\")", "    var z = zip(o, p)",
  "    print(\"z\")"] ==
  some ["move 1 move 2 made", "copy 1 move 101 move 101 move 101 move 101 copy 2 move 102 move 102 move 102 move 102 del 101", "del 102", "del 2", "del 1",
  "z"]

-- An iterator for a type parameter of the program (`ps_1`, `ps_12`).
#guard printed ["def f[T: Movable & Deinitable](var x: T): pass", "def main() raises:", "    var xs: List[Int] = [3, 1]", "    f(iter(xs))",
  "    f(enumerate(xs))", "    f(range(3))", "    f(zip(xs, xs))", "    print(\"a\")"] ==
  some ["a"]
#guard printed ["struct B[T: Movable & Deinitable](Movable):", "    var t: Self.T", "    def __init__(out self, var t: Self.T): self.t = t^", "def main() raises:",
  "    var xs: List[Int] = [3, 1]", "    var b = B(iter(xs))", "    print(next(b.t))", "    var c = B(enumerate(xs))", "    print(next(c.t)[1])"] ==
  some ["3", "3"]

-- No brackets, no third reversal, and braces are a sequence (`er_a1`, `er_a7`, `er_a14`, `rs_b2`).
#guard rejection ["def tw(x: Int) -> Int: return x", "def main():", "    var xs = [1, 2]", "    for x in map[tw](xs): print(x)"] matches some (.noMatchingInit ..)
#guard rejection ["def main():", "    var m = reversed[Int]([1,2])"] matches some (.ambiguousCall ..)
#guard rejection ["def main():", "    for x in enumerate(reversed(reversed(range(3)))): print(x[0])"] matches some (.violatedConstraint ..)
#guard printed ["def main() raises:", "    for x in reversed({3, 1, 1, 2}): print(x)", "    var it = reversed({4, 5})", "    print(next(it))",
  "    print(List(reversed({4, 5})))", "    print([x for x in reversed({4, 5})])"] ==
  some ["2", "1", "1", "3", "5", "[5, 4]", "[5, 4]"]

end MojoGrimoireTest.Parse.IteratorDeaths
