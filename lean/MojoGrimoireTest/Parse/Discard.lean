import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of `_ = e`, which evaluates `e` and discards its value (#250), and
of `var _ = e`, which is the same statement, and of reads of `_`, which
name no variable (#399). Each
expected result was recorded from the pinned compiler. A place, `p^`
included, and a call that returns a reference are only located: the
compiler neither copies nor moves them, though it checks `p^` as a
transfer. Any other value is destroyed after what the statement last
uses. The programs are parsed from text, then checked and run, one line
per string.
-/

namespace MojoGrimoireTest.Parse.Discard

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses, checks and runs the program whose lines are `ls`, after the
shared declarations. -/
private def go (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ ls))).toOption.map (run · 100000)
where
  decls := [
    "struct T(ImplicitlyCopyable):",
    "    var n: Int",
    "    def __init__(out self, n: Int):",
    "        self.n = n",
    "    def __deinit__(deinit self):",
    "        print(\"del T\", self.n)",
    "    def __add__(self, o: T) -> T:",
    "        print(\"add\")",
    "        return T(self.n + o.n)",
    "    def __bool__(self) -> Bool:",
    "        print(\"bool\", self.n)",
    "        return self.n > 0",
    "struct M(Movable):",
    "    var n: Int",
    "    def __init__(out self, n: Int):",
    "        self.n = n",
    "    def __deinit__(deinit self):",
    "        print(\"del M\", self.n)",
    "    def __bool__(self) -> Bool:",
    "        return self.n > 0",
    "struct S(Movable):",
    "    var f: M",
    "    def __init__(out self, n: Int):",
    "        self.f = M(n)",
    "def mk(n: Int) -> T:",
    "    print(\"mk\", n)",
    "    return T(n)",
    "def make(r: T) -> T:",
    "    return T(r.n + 10)",
    "def mkm(n: Int) -> M:",
    "    print(\"mkm\", n)",
    "    return M(n)",
    "def pick(ref a: M) -> ref [a] M:",
    "    return a"]

-- An `Int`, a `Bool` and a list are read, and stay usable.
#guard go [
  "def main():",
  "    var a = 1",
  "    var b = True",
  "    var xs: List[Int] = [1, 2]",
  "    _ = a",
  "    _ = b",
  "    _ = xs",
  "    _ = xs[0]",
  "    _ = a + 1",
  "    print(a, b, len(xs))"] == some (.finished ["1 True 2"])

-- A struct that cannot be copied is not copied, and dies at its last use.
#guard go ["def main():", "    var a = M(1)", "    _ = a", "    print(\"mid\")"] ==
  some (.finished ["del M 1", "mid"])

#guard go ["def main():", "    var a = M(1)", "    _ = a", "    print(a.n)", "    print(\"end\")"] ==
  some (.finished ["1", "del M 1", "end"])

-- An implicitly copyable one is not copied either: one `del T 1`.
#guard go ["def main():", "    var a = T(1)", "    _ = a", "    print(a.n)", "    print(\"end\")"] ==
  some (.finished ["1", "del T 1", "end"])

-- A field is read in place.
#guard go ["def main():", "    var s = S(4)", "    _ = s.f", "    print(\"mid\")"] ==
  some (.finished ["del M 4", "mid"])

-- The value of a call dies at once.
#guard go ["def main():", "    _ = mkm(3)", "    print(\"mid\")", "    _ = mkm(4)", "    print(\"end\")"] ==
  some (.finished ["mkm 3", "del M 3", "mid", "mkm 4", "del M 4", "end"])

-- It dies after the values its statement last uses, where an expression
-- statement destroys it before them.
#guard go ["def main():", "    var b = T(1)", "    _ = make(b)", "    print(\"end\")"] ==
  some (.finished ["del T 1", "del T 11", "end"])

#guard go ["def main():", "    var b = T(1)", "    make(b)", "    print(\"end\")"] ==
  some (.finished ["del T 11", "del T 1", "end"])

#guard go ["def main():", "    var a = T(1)", "    var b = T(2)", "    _ = a + b", "    print(\"end\")"] ==
  some (.finished ["add", "del T 2", "del T 1", "del T 3", "end"])

#guard go ["def main():", "    var b = T(2)", "    _ = mk(1) + b", "    print(\"end\")"] ==
  some (.finished ["mk 1", "add", "del T 1", "del T 2", "del T 3", "end"])

-- `and` gives a copy of the operand that decides, which dies at once.
#guard go [
  "def main():",
  "    var a = T(1)",
  "    var b = T(2)",
  "    _ = a and b",
  "    print(\"mid\")",
  "    print(a.n, b.n)"] ==
  some (.finished ["bool 1", "del T 2", "mid", "1 2", "del T 2", "del T 1"])

-- `_ = a^` checks a transfer but moves nothing.
#guard go ["def main():", "    var a = M(1)", "    _ = a^", "    print(a.n)"] ==
  some (.finished ["1", "del M 1"])

#guard go ["def main():", "    var a = M(1)", "    print(\"a\")", "    _ = a^", "    print(\"end\")"] ==
  some (.finished ["a", "del M 1", "end"])

#guard go ["def f(mut r: M):", "    _ = r^", "    print(r.n)",
  "def main():", "    var a = M(1)", "    f(a)", "    print(\"end\")"] ==
  some (.finished ["1", "del M 1", "end"])

#guard go ["def f(r: M):", "    _ = r^",
  "def main():", "    var a = M(1)", "    f(a)"] ==
  some (.rejected ⟨"f", .transferFromBorrowed (.var "r")⟩)

#guard go ["def main():", "    var xs: List[M] = [M(1)]", "    _ = xs[0]^"] ==
  some (.rejected ⟨"main", .transferFromElement (.index (.var "xs") (.int 0))⟩)

-- A reference that a call returns is not copied.
#guard go ["def main():", "    var a = M(1)", "    _ = pick(a)", "    print(a.n)"] ==
  some (.finished ["1", "del M 1"])

-- What a discard reads must be initialized.
#guard go ["def main():", "    var a = M(1)", "    var b = a^", "    _ = a", "    print(b.n)"] ==
  some (.rejected ⟨"main", .uninitializedUse (.var "a")⟩)

-- `and` on structs that cannot be copied copies one.
#guard go ["def main():", "    var a = M(1)", "    var b = M(2)", "    _ = a and b"] ==
  some (.rejected ⟨"main", .implicitCopy (.struct "M")⟩)

-- A name that nothing declares.
#guard go ["def main():", "    _ = nope"] ==
  some (.rejected ⟨"main", .unknownVariable "nope"⟩)

-- Discards in a loop and a branch.
#guard go [
  "def main():",
  "    var i = 0",
  "    while i < 2:",
  "        _ = mk(i)",
  "        print(\"body\", i)",
  "        i += 1",
  "    if i == 2:",
  "        _ = mk(9)",
  "    print(\"end\")"] ==
  some (.finished ["mk 0", "del T 0", "body 0", "mk 1", "del T 1", "body 1", "mk 9", "del T 9",
    "end"])

-- `_ = print(…)` prints, as the `print` statement does.
#guard go ["def main():", "    var a = 2", "    _ = print(\"p\", a)", "    print(\"end\")"] ==
  some (.finished ["p 2", "end"])

-- An index out of bounds stops the run.
#guard go ["def main():", "    var xs: List[Int] = [1, 2]", "    _ = xs[5]", "    print(\"end\")"] ==
  some (.failed .indexOutOfBounds [])

-- `var _ = e` is `_ = e`: nothing is declared, so a read of `_` after it,
-- an augmented assignment and a field assignment included, names no
-- variable (#399).
#guard go ["def main():", "    var _ = 5", "    print(_)"] ==
  some (.rejected ⟨"main", .unknownVariable "_"⟩)

#guard go ["def main():", "    _ = 1", "    print(_)"] ==
  some (.rejected ⟨"main", .unknownVariable "_"⟩)

#guard go ["def main():", "    _ += 1"] == some (.rejected ⟨"main", .unknownVariable "_"⟩)

#guard go ["def main():", "    var _ = 5", "    _ += 1"] ==
  some (.rejected ⟨"main", .unknownVariable "_"⟩)

#guard go ["def main():", "    _.n = 1"] == some (.rejected ⟨"main", .unknownVariable "_"⟩)

#guard go ["def main():", "    var _ = M(1)", "    _.n = 1"] ==
  some (.rejected ⟨"main", .unknownVariable "_"⟩)

#guard go ["def main():", "    var _ = M(1)", "    print(_.n)"] ==
  some (.rejected ⟨"main", .unknownVariable "_"⟩)

#guard go ["def main():", "    var _ = M(1)", "    var c = _^", "    print(\"end\")"] ==
  some (.rejected ⟨"main", .unknownVariable "_"⟩)

-- The value of `var _ = e` dies where that of `_ = e` does.
#guard go ["def main():", "    var b = T(1)", "    var _ = make(b)", "    print(\"end\")"] ==
  some (.finished ["del T 1", "del T 11", "end"])

#guard go ["def main():", "    var _ = mkm(1)", "    var _ = mkm(2)", "    print(\"end\")"] ==
  some (.finished ["mkm 1", "del M 1", "mkm 2", "del M 2", "end"])

-- A place is not copied, as with `_ = a`.
#guard go ["def main():", "    var a = M(1)", "    var _ = a", "    print(\"end\")"] ==
  some (.finished ["del M 1", "end"])

#guard go ["def main():", "    var _ = 5", "    _ = 6", "    print(\"end\")"] ==
  some (.finished ["end"])

end MojoGrimoireTest.Parse.Discard
