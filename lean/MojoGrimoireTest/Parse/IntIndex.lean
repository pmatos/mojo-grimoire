import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of an index into an `Int` (#127). Mojo's `Int` is `SIMD[DType.int, 1]`,
whose `__getitem__` and `__setitem__` read and write its one element, at
index 0, which is the `Int` itself. The pinned nightly ignores any other
index, a compiler bug (D-0009): the model checks an `Int`'s index as an
array's of length 1. The element has no memory origin, so no reference may
point into it. The compiler passes it to a `mut` parameter as a temporary that it
writes back after the call, last argument first, and to a `ref` parameter
as an immutable temporary (#222).
-/

namespace MojoGrimoireTest.Parse.IntIndex

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`; a syntax error gives
`none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parse ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- Functions that take an `Int` by each convention, one that returns a
reference to its `ref` parameter, and a struct with an `Int` field and
methods, operator methods among them, that take an `Int` by each
convention. -/
private def lib : List String := [
  "def three() -> Int:", "    return 3",
  "def inc(mut x: Int):", "    x += 1",
  "def rd(x: Int) -> Int:", "    return x[0]",
  "def same(ref a: Int) -> ref [a] Int:", "    return a",
  "def one(mut a: Int, b: Int):", "    a += 1", "    print(b)",
  "def two(mut a: Int, mut b: Int):", "    a += 1", "    b += 10",
  "def bump3(mut a: Int, mut b: Int, mut c: Int):", "    a += 1", "    b += 10", "    c += 100",
  "def mf(mut a: Int, ref b: Int):", "    a += 10", "    print(b)",
  "def pr(n: Int) -> Int:", "    print(\"eval\", n)", "    return n",
  "def seti(mut i: Int) -> Int:", "    i = 2", "    return 6",
  "def zero(mut i: Int) -> Int:", "    i = 0", "    return 6",
  "def clr(mut ys: List[Int]) -> Int:", "    ys = [5, 5, 5]", "    return 6",
  "@fieldwise_init", "struct S(Copyable, Movable):", "    var k: Int",
  "    def put(self, mut x: Int):", "        x += self.k",
  "    def peek(self, ref x: Int) -> Int:", "        return x + self.k",
  "    def __add__(self, mut o: Int) -> Int:", "        return self.k + o",
  "    def __radd__(self, mut o: Int) -> Int:", "        return self.k + o",
  "    def __iadd__(mut self, mut o: Int):", "        self.k += o",
  "    def __sub__(self, o: Int) -> Int:", "        return self.k - o",
  ""]

/-- The program of `lib` whose `main` declares `k = 7`, then runs `body`. -/
private def inMain (body : List String) : List String :=
  lib ++ "def main():" :: ("var k = 7" :: body).map ("    " ++ ·)

/-- Whether `main`, running `body`, prints the lines `out`. -/
private def prints (body : List String) (out : List String) : Bool :=
  runLines (inMain body) == some (.finished out)

/-- Whether `main`, running `body`, is rejected with the error `e`. -/
private def rejects (body : List String) (e : CheckError) : Bool :=
  runLines (inMain body) == some (.rejected ⟨"main", e⟩)

/-- Whether `main`, running `body`, prints the lines `out` and then fails
with an index out of bounds. -/
private def failsAfter (body : List String) (out : List String) : Bool :=
  runLines (inMain body) == some (.failed .indexOutOfBounds out)

/-- The place `k[i]`. -/
private def kAt (i : Int) : Place := .index (.var "k") (.int i)

-- Index 0 reads and writes the `Int`, also through a field, an element of
-- a list, a parameter, a `ref` binding and another index.
#guard prints ["print(k[0])"] ["7"]
#guard prints ["k[0] = 5", "print(k)"] ["5"]
#guard prints ["k[0] += 1", "print(k, k[0][0])"] ["8 8"]
#guard prints ["var s = S(7)", "s.k[0] = 9", "print(s.k[0])"] ["9"]
#guard prints ["var xs: List[Int] = [3, 4]", "xs[1][0] = 9", "print(xs)"] ["[3, 9]"]
#guard prints ["print(rd(4))"] ["4"]
#guard prints ["ref r = k", "r[0] = 3", "print(k)"] ["3"]
#guard prints ["var i = 0", "k[i] = 2", "print(k[i], k[1 - 1])"] ["2 2"]
#guard prints ["var j = k[0]^", "print(j)"] ["7"]
-- `k[i] = v` evaluates `i` before `v`, as `__setitem__` takes them, also
-- below an element of a list.
#guard prints ["k[pr(0)] = pr(5)", "print(k)"] ["eval 0", "eval 5", "5"]
#guard prints ["var xs: List[Int] = [1]", "xs[pr(0)][pr(0)] = pr(6)", "print(xs)"]
  ["eval 0", "eval 0", "eval 6", "[6]"]
-- The order follows the place's static type, whatever its list holds.
#guard prints ["var xss: List[List[Int]] = [[], [3], [4]]", "var i = 1",
    "xss[i][0][0] = seti(i)", "print(xss)"] ["[[], [6], [4]]"]
-- The index is an argument of `__setitem__`, read once the value is
-- evaluated: a place it is read from may change, but not be invalidated.
#guard prints ["var i = 1", "k[i] = zero(i)", "print(k, i)"] ["6 0"]
#guard failsAfter ["var i = 0", "k[i] = seti(i)"] []
#guard rejects ["var ys: List[Int] = [0]", "k[ys[0]] = clr(ys)"]
  (.invalidatedReference (.index (.var "ys") (.int 0)))
#guard rejects ["var xs: List[Int] = [1]", "var ys: List[Int] = [0]", "xs[0][ys[0]] = clr(ys)"]
  (.invalidatedReference (.index (.var "ys") (.int 0)))
#guard prints ["var xs: List[Int] = [1]", "var ys: List[Int] = [0]",
    "xs[0][ys[0] - 1 + 1] = clr(ys)", "xs[ys[0] - 5][0] = 4", "print(xs, ys)"] ["[4] [5, 5, 5]"]
-- So the value may not invalidate the `Int`'s location, as in a list.
#guard runLines (["def grow(mut xs: List[Int]) -> Int:", "    xs.append(7)", "    return 5",
    "def main():", "    var xs: List[Int] = [1, 2]", "    xs[0][0] = grow(xs)"]) matches
  some (.rejected ⟨"main", .invalidatedReference _⟩)
#guard prints ["k[0] = k + 1", "print(k)"] ["8"]
-- Passed `read` or `owned`, it is copied, to a function, a method or an
-- operator method.
#guard prints ["var s = S(2)", "var xs: List[Int] = [1]", "xs.append(k[0])",
    "print(rd(k[0]), s - k[0], xs)"] ["7 -5 [1, 7]"]

-- Passed `mut`, the compiler passes `k[i]` as a temporary that it writes
-- back after the call, the last argument first, and argument exclusivity
-- does not cover it; passed `ref`, as an immutable temporary.
#guard prints ["inc(k[0])", "print(k)"] ["8"]
#guard prints ["one(k[0], k)", "print(k)"] ["7", "8"]
#guard prints ["two(k[0], k)", "print(k)"] ["8"]
#guard prints ["mf(k, k[0])", "print(k)"] ["7", "17"]
#guard prints ["print(same(k[0]))"] ["7"]
#guard prints ["ref r = same(k[0])", "k = 9", "print(r)"] ["7"]
#guard prints ["var s = S(2)", "s.put(k[0])", "print(k)"] ["9"]
#guard prints ["var s = S(2)", "print(s.peek(k[0]), s + k[0], k[0] + s)"] ["9 9 9"]
#guard prints ["var s = S(2)", "s += k[0]", "print(s.k, k)"] ["9 7"]
#guard prints ["inc(k[0]^)", "print(k)"] ["8"]
#guard prints ["var s = S(7)", "inc(s.k[0])", "print(s.k)"] ["8"]
#guard prints ["var xs: List[Int] = [1]", "inc(xs[0][0])", "print(xs)"] ["[2]"]
-- The write-backs happen the last argument first.
#guard prints ["bump3(k[0], k[0], k[0])", "print(k)"] ["8"]
-- A computed index is evaluated once, and the write-back stores where the
-- base was located then.
#guard prints ["two(k[pr(0)], k[pr(0)])", "print(k)"] ["eval 0", "eval 0", "8"]
-- A `mut` temporary holds a reference into its base, so a change of the
-- base as a whole invalidates it.
#guard runLines (lib ++ ["def wipe(mut ys: List[Int], mut a: Int):",
    "    ys = [9, 9]", "def main():", "    var xs: List[Int] = [7, 8]",
    "    wipe(xs, xs[0][0])"]) ==
  some (.rejected ⟨"main",
    .invalidatedReference (.index (.index (.var "xs") (.int 0)) (.int 0))⟩)
-- A callee whose origin names a `read` `Int` parameter is rejected in its
-- signature, declared before `main` passes it `k[0]` (#225). Declared after
-- `main`, the compiler still reports it first, the model does not (#231).
#guard runLines (["def sr(a: Int) -> ref [a] Int:", "    return a"] ++ inMain ["print(sr(k[0]))"]) ==
  some (.rejected ⟨"sr", .escapingReference "sr"⟩)
-- Its index is checked as an `Int`'s element, so a constant out of its
-- range or negative is rejected, a computed one fails at run time.
#guard rejects ["inc(k[1])"] (.constantIndexOutOfBounds (kAt 1))
#guard rejects ["inc(k[0][1])"] (.constantIndexOutOfBounds (.index (kAt 0) (.int 1)))
#guard rejects ["inc(k[-1])"] (.negativeIndex (kAt (-1)))
#guard rejects ["var a = [1, 2]", "inc(a[5][0])"] (.constantIndexOutOfBounds (.index (.var "a") (.int 5)))
#guard rejects ["var a = [1, 2]", "inc(a[5][0])", "var b: Bool = 1"] (.typeMismatch .bool .int)
#guard rejects ["inc(k[zz])"] (.unknownVariable "zz")

-- `p op= e` evaluates the indices of `p` once (#1538), and `p = p op e`
-- twice.
#guard prints ["var xs: List[Int] = [0, 0]", "k[xs.pop()] += 1", "print(k, xs)"] ["8 [0]"]
#guard prints ["k[pr(0)] += 3", "print(k)"] ["eval 0", "10"]
#guard prints ["var xs: List[Int] = [1]", "xs[pr(0)][0] += 1", "print(xs)"] ["eval 0", "[2]"]
#guard prints ["k[pr(0)] = k[pr(0)] * 2", "print(k)"] ["eval 0", "eval 0", "14"]
-- A literal of one element is an index too (#1241), and an outer index's
-- type error comes before a constant out of range (#1240).
#guard prints ["k[[0]][0] += 1", "k[[0]][0] = k[[0]][0] + 1", "print(k)"] ["9"]
#guard rejects ["k[1][True] += 1"] (.typeMismatch .int .bool)
#guard rejects ["k[1][True] = k[1][True] + 1"] (.typeMismatch .int .bool)
#guard rejects ["k[1] += 1"] (.constantIndexOutOfBounds (kAt 1))
#guard prints ["var i = 0", "k[i] += 1", "k[0] *= 2", "print(k)"] ["16"]
#guard prints ["var xs: List[Int] = [1]", "var i = 0", "xs[i][0] -= 3", "print(xs)"] ["[-2]"]

-- Any other index is checked as an array's of length 1 (D-0009): a
-- constant one out of range or negative is rejected, a computed one fails
-- at run time.
#guard rejects ["print(k[1])"] (.constantIndexOutOfBounds (kAt 1))
#guard rejects ["k[1] = 5"] (.constantIndexOutOfBounds (kAt 1))
#guard rejects ["print(k[-1])"] (.negativeIndex (kAt (-1)))
#guard rejects ["k[-1] = 5"] (.negativeIndex (kAt (-1)))
#guard rejects ["print(k[0][1])"] (.constantIndexOutOfBounds (.index (kAt 0) (.int 1)))
#guard failsAfter ["print(k[0])", "print(k[three()])"] ["7"]
#guard failsAfter ["k[three()] = 5"] []
#guard failsAfter ["var xs: List[Int] = [0, 2]", "print(k[xs.pop()])"] []

-- The element has no memory origin: no reference may point into it.
#guard rejects ["ref r = k[0]"] (.escapingReference "main")
#guard rejects ["ref r = k", "ref q = r[0]"] (.escapingReference "main")
#guard runLines (lib ++ ["def f(ref k: Int) -> ref [k] Int:", "    return k[0]",
    "def main():", "    var k = 7", "    print(f(k))"]) ==
  some (.rejected ⟨"f", .escapingReference "f"⟩)
-- A reference returned through a `ref` parameter given `k[0]` is a call
-- passing `k[0]` `ref`, as above.
#guard runLines (lib ++ ["def f(ref k: Int) -> ref [k] Int:", "    return same(k[0])",
    "def main():", "    var k = 7", "    print(f(k))"]) ==
  some (.rejected ⟨"f", .escapingReference "f"⟩)
-- The compiler finds that once it has typed the place, and, in a return,
-- compared its type with the result's, before a later error, but after an
-- unknown name in its index.
#guard runLines (lib ++ ["def f(ref k: Int) -> ref [k] Bool:", "    return k[0]",
    "def main():", "    var k = 7", "    print(f(k))"]) ==
  some (.rejected ⟨"f", .typeMismatch .bool .int⟩)
-- The temporary is no place that may be changed, so a `ref` bound to it
-- cannot be assigned, nor one whose other origin is a place.
#guard rejects ["ref r = same(k[0])", "r = 5"] (.immutablePlace (.var "r"))
#guard runLines (lib ++ ["def pick(ref a: Int, ref s: S) -> ref [a, s] S:", "    return s",
    "def main():", "    var k = 7", "    var s = S(1)", "    ref r = pick(k[0], s)", "    r = S(2)"]) ==
  some (.rejected ⟨"main", .immutablePlace (.var "r")⟩)
#guard rejects ["ref r = k[-1]"] (.escapingReference "main")
#guard rejects ["ref r = k[zz]"] (.unknownVariable "zz")
-- An index out of range is reported late: an unknown function in the
-- value assigned comes first.
#guard rejects ["k[0][1] = zz()"] (.unknownVariable "zz")

-- An operator whose operand passes `k[0]` `ref` is such a call too: the
-- temporary makes the left reference immutable, so the compiler calls the
-- reflected operator of the right operand.
#guard runLines (["@fieldwise_init", "struct S(Copyable, Movable):", "    var v: Int",
    "    def __add__(mut self, o: T) -> Int:", "        return self.v + o.w",
    "@fieldwise_init", "struct T(Copyable, Movable):", "    var w: Int",
    "    def __radd__(self, o: S) -> Int:", "        return o.v * 100 + self.w",
    "def pick(ref a: Int, ref s: S) -> ref [a, s] S:", "    return s",
    "def main():", "    var k = 7", "    var s = S(1)", "    print(pick(k[0], s) + T(2))"]) ==
  some (.finished ["102"])

-- An index must be an `Int`; `__getitem__` of an `Int` has one overload.
#guard rejects ["print(k[True])"] (.typeMismatch .int .bool)
#guard rejects ["k[0] = True"] (.typeMismatch .int .bool)
-- `k` must be initialized, and may be changed only where it may.
#guard rejects ["var u: Int", "print(u[0])"] (.uninitializedUse (.index (.var "u") (.int 0)))
#guard runLines (lib ++ ["def f(k: Int):", "    k[0] = 5", "def main():", "    f(1)"]) ==
  some (.rejected ⟨"f", .immutablePlace (.index (.var "k") (.int 0))⟩)

end MojoGrimoireTest.Parse.IntIndex
