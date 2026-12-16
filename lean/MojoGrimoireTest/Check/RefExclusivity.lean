import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer

/-!
Tests of argument exclusivity for locations passed to `ref` parameters
(#381, #1395) and of references with several origins passed by `read`
(#86). A `ref` parameter promises read-only access, so the compiler
borrows its argument immutably: it may overlap another immutable borrow,
but not a mutable one. A source that the checker accepts must also pass
the explicit recheck of its elaboration, so each accepted program here
is rechecked too. The comments give the compiler's result (nightly
1.4.0.dev2026121305); `tests/conformance/refs/exclusive_ref_*` cover
the same distinctions.
-/

namespace MojoGrimoireTest.Check.RefExclusivity

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

private def decls : List String := [
  "@fieldwise_init",
  "struct W(ImplicitlyCopyable):",
  "    var n: Int",
  "    def compare(ref self, other: Self):",
  "        print(self.n == other.n)",
  "    def __deinit__(deinit self):",
  "        print(\"drop\", self.n)",
  "def inspect(var a: W, ref xs: List[W], w: W):",
  "    print(w.n)",
  "def share(var a: W, xs: List[W], w: W):",
  "    print(w.n)",
  "def both(ref a: W, ref b: W):",
  "    print(a.n + b.n)",
  "def two(ref a: W, b: W):",
  "    print(a.n + b.n)",
  "def fixed(w: W) -> ref [w] W:",
  "    return w",
  "def keep(var a: W, ref w: W, xs: List[W]):",
  "    print(w.n)",
  "@fieldwise_init",
  "struct P(Copyable):",
  "    var w: W",
  "    var k: W",
  "def bump(var a: W, mut w: W, k: W):",
  "    w.n += k.n",
  "def mixed(ref a: W, mut b: W):",
  "    b.n += a.n"]

/-- The rejection of the source whose functions after the declarations are
the lines `ls`, or `none` when the source check accepts it and the explicit
recheck of its elaboration accepts it too. A source that the check accepts
and the recheck rejects is reported as `some ("recheck", e)`. -/
private def verdict (ls : List String) : Option (Name × CheckError) :=
  match parse ("\n".intercalate (decls ++ ls)) with
  | .error _ => some ("parse", .unknownVariable "")
  | .ok p => match SourceProgram.ofCore? p with
    | none => some ("source", .unknownVariable "")
    | some s => match checkSource s with
      | .error r => some (r.decl, r.error)
      | .ok ir => match checkElaborated ir with
        | .error r => some ("recheck", r.error)
        | .ok () => none

-- The counterexample of #512 and #514: a list passed to `ref`, a reference
-- to its element passed by `read`, and a dying by-value argument. Both
-- borrows are immutable, and the compiler prints `drop 3`, `drop 3`, `4`,
-- `drop 4`.
#guard verdict ["def main():", "    var a = W(3)", "    var xs: List[W] = [W(4)]",
    "    ref w = xs[0]", "    inspect(a, xs, w)"] == none

-- The same call with the list passed by `read`: both borrows are immutable,
-- and the compiler prints `drop 3`, `drop 3`, `4`, `drop 4`.
#guard verdict ["def main():", "    var a = W(3)", "    var xs: List[W] = [W(4)]",
    "    ref w = xs[0]", "    share(a, xs, w)"] == none

-- One variable passed to two `ref` parameters: the compiler prints `2`,
-- `drop 1`.
#guard verdict ["def main():", "    var w = W(1)", "    both(w, w)"] == none

-- A `ref self` receiver and the same variable by `read`: the compiler
-- prints `True`, `drop 1`.
#guard verdict ["def main():", "    var w = W(1)", "    w.compare(w)"] == none

-- A `ref` parameter forwarded to `ref` and `read`: the compiler prints
-- `2`, `drop 1`.
#guard verdict ["def g(ref w: W):", "    two(w, w)", "def main():", "    var w = W(1)", "    g(w)"] ==
  none

-- One variable passed to `ref` and to `mut` is still rejected.
#guard verdict ["def main():", "    var w = W(1)", "    mixed(w, w)"] ==
  some ("main", .argumentExclusivity (.var "w"))

-- A reference returned through `ref` parameters, one of them passed a
-- `mut` parameter, beside that parameter by `ref`: the compiler prints
-- `[5] [[1], [2]]`, `[[1], [2]]`.
#guard verdict [
    "def pick(ref a: List[List[Int]], ref b: List[Int]) -> ref [a, b] List[Int]:",
    "    return b", "def pair(ref x: List[Int], yss: List[List[Int]]):", "    print(x, yss)",
    "def f(mut xss: List[List[Int]], ref ys: List[Int]):", "    ref r = pick(xss, ys)",
    "    pair(r, xss)", "def main():", "    var xss: List[List[Int]] = [[1], [2]]",
    "    var ys: List[Int] = [5]", "    f(xss, ys)", "    print(xss)"] == none

-- A `read` parameter passed to both: two immutable borrows may overlap. The
-- compiler prints `2`, `2`, `drop 1`.
#guard verdict ["def g(w: W):", "    both(w, w)", "    two(w, w)", "def main():",
    "    var w = W(1)", "    g(w)"] == none

-- A reference returned through a `read` parameter is immutable, so it may
-- overlap a `read` argument. The compiler prints `2`, `drop 1`.
#guard verdict ["def main():", "    var w = W(1)", "    ref r = fixed(w)", "    two(r, w)"] == none

-- An element passed to `ref` beside its list by `read`, with a
-- dying by-value argument: the compiler borrows the element from the list,
-- which may be read meanwhile, and prints `drop 3`, `drop 3`, `4`, `drop 4`.
#guard verdict ["def main():", "    var a = W(3)", "    var xs: List[W] = [W(4)]",
    "    keep(a, xs[0], xs)"] == none

-- So is an element of a `ref` parameter beside the parameter by `read`; the
-- compiler prints `drop 1`, `4`, `drop 4`, `drop 5`.
#guard verdict ["def g(ref xs: List[W]):", "    keep(W(1), xs[0], xs)", "def main():",
    "    var xs: List[W] = [W(4), W(5)]", "    g(xs)"] == none

-- Two elements of a list passed to `ref` parameters: the compiler prints
-- `9`, `drop 4`, `drop 5`.
#guard verdict ["def h(ref xs: List[W]):", "    both(xs[0], xs[1])", "def main():",
    "    var xs: List[W] = [W(4), W(5)]", "    h(xs)"] == none

-- Two fields of one element are disjoint: the compiler prints `drop 5`,
-- `drop 5`, `3`, `drop 3`, `drop 2`.
#guard verdict ["def main():", "    var b = W(5)", "    var ps: List[P] = [P(W(1), W(2))]",
    "    bump(b, ps[0].w, ps[0].k)", "    print(ps[0].w.n)"] == none

-- An element passed `mut` beside its list by `read`, with a dying by-value
-- argument, is rejected by the source check, not by the recheck, as the
-- compiler rejects it (#557).
#guard verdict ["def grow(var a: W, mut w: W, xs: List[W]):", "    w.n += len(xs)",
    "def main():", "    var a = W(3)", "    var xs: List[W] = [W(4)]",
    "    grow(a, xs[0], xs)"] matches some ("main", .argumentExclusivity _)

-- The same field of two elements may be the same location.
#guard verdict ["def main():", "    var b = W(5)", "    var ps: List[P] = [P(W(1), W(2))]",
    "    bump(b, ps[0].w, ps[1].w)"] matches some ("main", .argumentExclusivity _)

-- #86. A reference with several origins, returned through `ref`
-- parameters, is borrowed immutably beside a `read` argument: the
-- compiler accepts each of these, and prints `drop 5`, `drop 1`, `1`,
-- `drop 1`. In the last one `a` is a parameter, which lives until `main`'s
-- call ends, so `1` comes before both `drop 1`.
private def choices : List String := [
  "def total(a: Int, b: Int) -> Int:",
  "    return a + b",
  "def pick(ref a: W, ref b: W, left: Bool) -> ref [a, b] W:",
  "    if left:",
  "        return a",
  "    return b",
  "def same(ref w: W) -> ref [w] W:",
  "    return w",
  "def first(a: W, b: W) -> W:",
  "    return a"]

private def uses (body : List String) : Option (Name × CheckError) :=
  verdict (choices ++ ["def main():", "    var a = W(1)", "    var b = W(5)"] ++
    body.map ("    " ++ ·))

#guard uses ["a = first(pick(a, b, True), b)", "print(a.n)"] == none
#guard uses ["a = first(a, pick(a, b, False))", "print(a.n)"] == none
#guard uses ["ref r = pick(a, b, True)", "a = first(r, b)", "print(a.n)"] == none
#guard uses ["a = first(same(pick(a, b, True)), b)", "print(a.n)"] == none
#guard verdict (choices ++ ["def f(ref a: W):", "    var b = W(5)",
    "    var c = first(pick(a, b, True), b)", "    print(c.n)",
    "def main():", "    var a = W(1)", "    f(a)"]) == none

-- A single origin can be read twice. A read-only origin makes the
-- combined reference immutable. Passing a value copies it.
#guard uses ["a = first(same(a), a)", "print(a.n)"] == none
#guard uses ["ref r = a", "a = first(r, a)", "print(a.n)"] == none
#guard uses ["a = first(pick(fixed(a), b, True), b)", "print(a.n)"] == none
#guard uses ["a = first(pick(a, b, True), W(3))", "print(a.n)"] == none
#guard uses ["ref r = pick(a, b, True)", "print(total(r.n, b.n))"] == none

end MojoGrimoireTest.Check.RefExclusivity
