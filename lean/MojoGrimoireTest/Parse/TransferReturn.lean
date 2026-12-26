import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of `return p^` in a function that returns a reference (#1025). The
compiler borrows `p` there: the reference names `p`, checked as for
`return p`, and `p` is not moved. `p` is checked as any borrowed transfer
is, so it must be whole and may be neither borrowed nor an element, and a
`var` parameter lives until the return. Each expected outcome is the
compiler's, though for a partly moved `p` it names the field and the model
names `p`. The programs are parsed from text, one line per string, after
the shared declarations.
-/

namespace MojoGrimoireTest.Parse.TransferReturn

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations every program starts with. -/
private def decls : List String := [
  "@fieldwise_init",
  "struct S(Movable):",
  "    var v: Int",
  "    def __deinit__(deinit self):",
  "        print(\"del\", self.v)",
  "@fieldwise_init",
  "struct W(Movable):",
  "    var x: List[Int]",
  "def take(var x: List[Int]):",
  "    print(len(x))"]

/-- Parses, checks and runs the program whose lines are `ls`, after the
declarations. -/
private def go (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ ls))).toOption.map (run · 100000)

/-- The output of a program that finishes. -/
private def prints (out : List String) : Option Outcome := some (.finished out)

/-- The rejection of the function `f` with the error `e`. -/
private def rejects (e : CheckError) (f : Name := "f") : Option Outcome :=
  some (.rejected ⟨f, e⟩)

/-- Checks a function `f` with the header `head` and the body `body`, which
an empty `main` follows. -/
private def checkF (head : String) (body : List String) : Option Outcome :=
  go (head :: body.map ("    " ++ ·) ++ ["def main():", "    print(1)"])

/-- The variable `x`. -/
private def v (x : Name) : Place := .var x

-- A parameter in the origin is returned by its place.
#guard checkF "def f(mut a: List[Int]) -> ref [a] List[Int]:" ["return a^"] == prints ["1"]
#guard checkF "def f(var a: List[Int]) -> ref [a] List[Int]:" ["return a^"] == prints ["1"]
#guard checkF "def f(mut a: List[Int]) -> ref [a] List[Int]:" ["return (a^)"] == prints ["1"]

-- The reference names the argument, which is not moved.
#guard go ["def f(var a: List[Int]) -> ref [a] List[Int]:", "    return a^",
    "def main():", "    var xs: List[Int] = [1, 2, 3]", "    ref r = f(xs^)",
    "    xs = [4, 5]", "    print(len(r))"] == prints ["2"]
#guard go ["def f(mut a: List[Int]) -> ref [a] List[Int]:", "    return a^",
    "def main():", "    var xs: List[Int] = [1]", "    ref r = f(xs)",
    "    r.append(2)", "    print(len(xs))"] == prints ["2"]

-- So it is inside `if` and `while`.
#guard go ["def f(mut a: List[Int], mut b: List[Int], c: Bool) -> ref [a, b] List[Int]:",
    "    if c:", "        return a^", "    return b",
    "def main():", "    var x: List[Int] = [1]", "    var y: List[Int] = [1, 2]",
    "    print(len(f(x, y, True)))", "    print(len(f(x, y, False)))",
    "    print(len(x))"] == prints ["1", "2", "1"]
#guard go ["def f(mut a: List[Int], c: Bool) -> ref [a] List[Int]:", "    while c:",
    "        return a^", "    return a", "def main():", "    var x: List[Int] = [1]",
    "    print(len(f(x, True)))"] == prints ["1"]

-- A borrowed place cannot be transferred, whether the origin names it or not.
#guard checkF "def f(a: List[Int]) -> ref [a] List[Int]:" ["return a^"] ==
  rejects (.transferFromBorrowed (v "a"))
#guard checkF "def f(ref a: List[Int]) -> ref [a] List[Int]:" ["return a^"] ==
  rejects (.transferFromBorrowed (v "a"))
#guard checkF "def f(a: List[Int], mut b: List[Int]) -> ref [b] List[Int]:" ["return a^"] ==
  rejects (.transferFromBorrowed (v "a"))
#guard checkF "def f(a: List[Int]) -> ref [a] Int:" ["return a^"] ==
  rejects (.transferFromBorrowed (v "a"))

-- Nor can an element, or a place reached through a `ref` binding.
#guard checkF "def f(mut a: List[Int]) -> ref [a] List[Int]:" ["ref r = a", "return r^"] ==
  rejects (.transferFromElement (.deref unownedPlace (.place (v "r"))))
#guard checkF "def f(mut a: Array[List[Int], 2]) -> ref [a] List[Int]:" ["return a[0]^"] ==
  rejects (.transferFromElement (.index (v "a") (.int 0)))

-- The origin is checked as for `return p`.
#guard checkF "def f(var a: List[Int]) -> ref [a] List[Int]:"
    ["var b: List[Int] = [1]", "return b^"] == rejects (.escapingReference "f")
#guard checkF "def f(var a: List[Int], b: List[Int]) -> ref [b] List[Int]:" ["return a^"] ==
  rejects (.escapingReference "f")
-- A field shares its struct's origin, so it may be returned, through `^`
-- too, which is ignored as for `return a^` (#1395).
#guard checkF "def f(mut a: W) -> ref [a] List[Int]:" ["return a.x^"] == prints ["1"]
#guard checkF "def f(mut a: W) -> ref [a] List[Int]:" ["return a^.x"] == prints ["1"]

-- The type comes before the origin. An `Int` element's `^` has no effect.
#guard checkF "def f(mut a: List[Int]) -> ref [a] Int:" ["return a^"] ==
  rejects (.typeMismatch .int (.list .int))
#guard checkF "def f(mut a: List[Int]) -> ref [a] Int:" ["return a[0]^"] ==
  rejects (.escapingReference "f")

-- `p` must be whole, though `return p` is accepted after a move.
#guard checkF "def f(var a: List[Int]) -> ref [a] List[Int]:" ["take(a^)", "return a^"] ==
  rejects (.uninitializedUse (v "a"))
#guard checkF "def f(mut a: List[Int], c: Bool) -> ref [a] List[Int]:"
    ["if c:", "    take(a^)", "    a = [1]", "return a^"] == prints ["1"]
#guard checkF "def f(var a: List[Int], c: Bool) -> ref [a] List[Int]:"
    ["if c:", "    take(a^)", "return a^"] == rejects (.uninitializedUse (v "a"))
#guard checkF "def f(var a: W) -> ref [a] W:" ["take(a.x^)", "return a^"] ==
  rejects (.uninitializedUse (v "a"))
#guard checkF "def f(var a: List[Int]) -> ref [a] List[Int]:" ["take(a^)", "return a"] ==
  prints ["1"]

-- The origin and the type come before initialization.
#guard checkF "def f(var a: List[Int], b: List[Int]) -> ref [b] List[Int]:"
    ["take(a^)", "return a^"] == rejects (.escapingReference "f")
#guard checkF "def f(var a: List[Int]) -> ref [a] Int:" ["take(a^)", "return a^"] ==
  rejects (.typeMismatch .int (.list .int))

-- A `mut` argument is not moved, and lives to its own last use.
#guard go ["def f(mut a: S) -> ref [a] S:", "    print(\"in\")", "    return a^",
    "def main():", "    var s = S(1)", "    ref r = f(s)", "    print(\"got\", r.v)",
    "    print(\"s\", s.v)", "    print(\"end\")"] ==
  prints ["in", "got 1", "s 1", "del 1", "end"]

-- A `var` parameter lives until the return.
#guard go ["def f(var a: S) -> ref [a] S:", "    print(\"in\")", "    return a^",
    "def main():", "    var s = S(1)", "    ref r = f(s^)", "    print(\"got\")",
    "    s = S(2)", "    print(\"got\", r.v)", "    print(\"end\")"] ==
  prints ["in", "del 1", "got", "got 2", "del 2", "end"]
#guard go ["def f(var a: S, var b: S) -> ref [a] S:", "    print(\"in\")", "    return a^",
    "def main():", "    var s = S(1)", "    ref r = f(s^, S(7))", "    print(\"got\")",
    "    s = S(2)", "    print(\"got\", r.v)", "    print(\"end\")"] ==
  prints ["del 7", "in", "del 1", "got", "got 2", "del 2", "end"]
#guard go ["def f(var a: S) -> ref [a] S:", "    print(a.v)", "    print(\"in\")",
    "    return a^", "def main():", "    var s = S(1)", "    ref r = f(s^)",
    "    print(\"end\")"] == prints ["1", "in", "del 1", "end"]
#guard go ["def f(var a: S, c: Bool) -> ref [a] S:", "    if c:", "        return a^",
    "    print(\"after\")", "    return a^", "def main():", "    var s = S(1)",
    "    ref r = f(s^, False)", "    print(\"end\")"] == prints ["after", "del 1", "end"]

end MojoGrimoireTest.Parse.TransferReturn
