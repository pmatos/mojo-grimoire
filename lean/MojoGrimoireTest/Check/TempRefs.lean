import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the routes to a temporary origin argument, including a subscript
that Mojo reads late (#378) and one in a place's index (#377): each
accepted route gives the compiler's output (nightly 1.3.0.dev2026111905)
in its comment. Then come the routes that the checker still keeps
rejected, each naming the issue that will make the model accept it (#379),
and the aliases through a temporary, which the compiler rejects too. Each
program is parsed from text, one line per string, after the shared
declarations.
-/

namespace MojoGrimoireTest.Check.TempRefs

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations every program starts with. `S2` has a subscript that
Mojo reads late, since it declares `__setitem__` (#191). -/
private def decls : List String := [
  "@fieldwise_init",
  "struct T(Movable):",
  "    var v: Int",
  "    def __deinit__(deinit self):",
  "        print(\"drop\", self.v)",
  "@fieldwise_init",
  "struct P(ImplicitlyCopyable):",
  "    var v: Int",
  "    def __deinit__(deinit self):",
  "        print(\"pdrop\", self.v)",
  "struct S2(Movable):",
  "    var n: Int",
  "    def __init__(out self):",
  "        self.n = 0",
  "    def __getitem__(self, i: Int) -> P:",
  "        print(\"get\", i)",
  "        return P(i + 7)",
  "    def __setitem__(mut self, i: Int, v: Int):",
  "        print(\"set\", i)",
  "def same(ref x: T) -> ref [x] T:",
  "    return x",
  "def psame(ref x: P) -> ref [x] P:",
  "    return x",
  "def pick(ref a: T, ref b: T, first: Bool) -> ref [a, b] T:",
  "    if first:",
  "        return a",
  "    return b",
  "def rsame(x: P) -> ref [x] P:",
  "    return x",
  "def ppick(ref a: P, ref b: P, first: Bool) -> ref [a, b] P:",
  "    if first:",
  "        return a",
  "    return b",
  "def rpick(a: P, b: P, first: Bool) -> ref [a, b] P:",
  "    if first:",
  "        return a",
  "    return b",
  "def rd(x: P) -> Int:",
  "    print(\"rd\", x.v)",
  "    return x.v",
  "def vv(ref x: T) -> Int:",
  "    return x.v",
  "def pz(x: T) -> Int:",
  "    print(\"pz\", x.v)",
  "    return x.v",
  "def mk(v: Int) -> T:",
  "    print(\"mk\", v)",
  "    return T(v)",
  "def pmk(v: Int) -> P:",
  "    print(\"pmk\", v)",
  "    return P(v)",
  "def tell(n: Int) -> Int:",
  "    print(\"tell\", n)",
  "    return n",
  "def rpick3(a: P, b: P, c: P, first: Bool) -> ref [a, b, c] P:",
  "    if first:",
  "        return a",
  "    return c"]

/-- The error that rejects the program whose functions after the
declarations are the lines `ls`, and the function it is in. -/
private def rejection (ls : List String) : Option (Name × CheckError) :=
  match parse ("\n".intercalate (decls ++ ls)) with
  | .ok p => match run p 100000 with
    | .rejected r => some (r.decl, r.error)
    | _ => none
  | .error _ => none

/-- The lines that the program whose functions after the declarations are
the lines `ls` prints, when it is accepted. -/
private def prints (ls : List String) : Option (List String) :=
  match parse ("\n".intercalate (decls ++ ls)) with
  | .ok p => match run p 100000 with
    | .finished out => some out
    | _ => none
  | .error _ => none

-- A late subscript as an origin argument of a `ref` binding (#378). The
-- compiler prints `get 1`, `mid`, `rd 8`, `pdrop 8`, `pdrop 5`, `8`.
#guard prints ["def main():", "    var s = S2()", "    ref r = rpick(s[1], P(5), True)",
    "    print(\"mid\")", "    print(rd(r))"] ==
  some ["get 1", "mid", "rd 8", "pdrop 8", "pdrop 5", "8"]

-- The same inside a function, whose other origin argument is a parameter.
-- The compiler prints `get 2`, `mid`, `rd 9`, `pdrop 9`, `pdrop 1`, `9`.
#guard prints ["def g(ref y: P) -> Int:", "    var s = S2()",
    "    ref r = rpick(s[2], y, True)", "    print(\"mid\")", "    return rd(r)",
    "def main():", "    var a = P(1)", "    print(g(a))"] ==
  some ["get 2", "mid", "rd 9", "pdrop 9", "pdrop 1", "9"]

-- A late subscript one call deeper, as the origin argument of a call that
-- is itself an origin argument. The compiler prints `get 1`, `mid`,
-- `rd 8`, `pdrop 8`, `pdrop 5`, `8`.
#guard prints ["def main():", "    var s = S2()", "    ref r = psame(rpick(s[1], P(5), True))",
    "    print(\"mid\")", "    print(rd(r))"] ==
  some ["get 1", "mid", "rd 8", "pdrop 8", "pdrop 5", "8"]

-- The compiler prints `get 1`, `mid`, `rd 8`, `pdrop 8`, `pdrop 5`, `8`.
#guard prints ["def main():", "    var s = S2()", "    var a = P(5)",
    "    ref r = ppick(rsame(s[1]), a, True)", "    print(\"mid\")", "    print(rd(r))"] ==
  some ["get 1", "mid", "rd 8", "pdrop 8", "pdrop 5", "8"]

-- In a loop body. The compiler prints `get 0`, `rd 7`, `pdrop 7`, `7`,
-- `get 1`, `rd 8`, `pdrop 8`, `8`.
#guard prints ["def main():", "    var s = S2()", "    var i = 0", "    while i < 2:",
    "        ref r = psame(rsame(s[i]))", "        print(rd(r))", "        i += 1"] ==
  some ["get 0", "rd 7", "pdrop 7", "7", "get 1", "rd 8", "pdrop 8", "8"]

-- The repro: the getter's value lives until the reference's last use, which
-- is the `rd` call. The compiler prints `get 1`, `rd 8`, `pdrop 8`,
-- `pdrop 5`, `8`.
#guard prints ["def main():", "    var s = S2()", "    print(rd(rpick(s[1], P(5), True)))"] ==
  some ["get 1", "rd 8", "pdrop 8", "pdrop 5", "8"]

-- A getter and an ordinary temporary of the same call, whose value the getter
-- is read after: the getter's hidden variable is declared after the
-- ordinary one, so it dies first. The compiler prints `get 1`, `get 2`,
-- `rd 8`, `pdrop 9`, `pdrop 8`, `pdrop 5`, `8`.
#guard prints ["def main():", "    var s = S2()", "    print(rd(rpick3(s[1], P(5), s[2], True)))"] ==
  some ["get 1", "get 2", "rd 8", "pdrop 9", "pdrop 8", "pdrop 5", "8"]

-- A late subscript as the second origin argument. The compiler prints
-- `get 1`, `rd 8`, `pdrop 8`, `pdrop 5`, `8`, then `get 1`, `rd 6`,
-- `pdrop 8`, `pdrop 6`, `6`.
#guard prints ["def main():", "    var s = S2()", "    print(rd(rpick(P(5), s[1], False)))",
    "    print(rd(rpick(P(6), s[1], True)))"] ==
  some ["get 1", "rd 8", "pdrop 8", "pdrop 5", "8", "get 1", "rd 6", "pdrop 8", "pdrop 6", "6"]

-- The getter's arguments are evaluated where the subscript is located, but
-- its call comes once every argument after it is. The compiler prints
-- `tell 1`, `tell 5`, `get 1`, `rd 8`, `pdrop 8`, `pdrop 5`, `8`, then
-- `tell 2`, `tell 3`, `get 2`, `get 3`, `rd 9`, `pdrop 10`, `pdrop 9`, `9`.
#guard prints ["def main():", "    var s = S2()",
    "    print(rd(rpick(s[tell(1)], P(tell(5)), True)))",
    "    print(rd(rpick(s[tell(2)], s[tell(3)], True)))"] ==
  some ["tell 1", "tell 5", "get 1", "rd 8", "pdrop 8", "pdrop 5", "8",
    "tell 2", "tell 3", "get 2", "get 3", "rd 9", "pdrop 10", "pdrop 9", "9"]

-- A list or array element as an origin argument. The compiler prints
-- `rd 3`, `pdrop 5`, `pdrop 3`, `3`, then `rd 4`, `pdrop 6`, `pdrop 4`, `4`.
#guard prints ["def main():", "    var xs: List[P] = [P(3)]",
    "    print(rd(rpick(xs[0], P(5), True)))", "    var ys: Array[P, 1] = [P(4)]",
    "    print(rd(rpick(ys[0], P(6), True)))"] ==
  some ["rd 3", "pdrop 5", "pdrop 3", "3", "rd 4", "pdrop 6", "pdrop 4", "4"]

-- A temporary origin argument in a read place's index (#377) is named and
-- dies when the index is read: the compiler prints `mk 1`, `pz 1`,
-- `drop 1`, `20`.
#guard prints ["def main():", "    var xs = [10, 20, 30]", "    print(xs[pz(same(mk(1)))])"] ==
  some ["mk 1", "pz 1", "drop 1", "20"]

-- The same in the index of a place bound with `ref`. The compiler prints
-- `mk 2`, `pz 2`, `drop 2`, `2`, `drop 0`, `drop 1`, `drop 2`.
#guard prints ["def main():", "    var ts = [T(0), T(1), T(2)]",
    "    ref e = ts[pz(same(mk(2)))]", "    print(e.v)"] ==
  some ["mk 2", "pz 2", "drop 2", "2", "drop 0", "drop 1", "drop 2"]

-- An expression statement that returns a reference through one bound to a
-- temporary (#379). The compiler prints `pmk 1`, `1`, `pdrop 1`.
#guard rejection ["def main():", "    ref r = psame(pmk(1))", "    psame(r)", "    print(r.v)"] ==
  some ("main", .notAPlace "psame")

-- A reference into a temporary and a place it aliases, passed to the
-- other `ref` parameter: both borrows are immutable (#381, #1395), and the
-- compiler prints `drop 1`, `drop 5`, `5`.
#guard prints ["def main():", "    var y = T(5)", "    ref r = pick(y, T(1), True)",
    "    print(vv(pick(r, y, False)))"] == some ["drop 1", "drop 5", "5"]

#guard prints ["def main():", "    var y = T(5)",
    "    print(vv(pick(pick(y, T(1), True), y, False)))"] == some ["drop 1", "drop 5", "5"]

end MojoGrimoireTest.Check.TempRefs
