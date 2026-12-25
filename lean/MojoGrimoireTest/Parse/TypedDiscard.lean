import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the typed discard `_: T = e`, also written `var _: T = e`, of
`_: T` and `var _: T` with no value, of a bare `var _`, and of
`ref _ = e` (#401, #756). Each expected result was recorded from the
pinned compiler. The typed discard checks `e` against `T`, but by
reference, as `_ = e` does: a place is neither copied nor moved, and any
other value dies after what the statement last uses. None of these forms
declares `_`. The programs are parsed from text, then checked and run, one
line per string.
-/

namespace MojoGrimoireTest.Parse.TypedDiscard

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses, checks and runs the program whose lines are `ls`, after the
shared declarations. -/
private def go (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ ls))).toOption.map (run · 100000)
where
  decls := [
    "struct M(Movable):",
    "    var n: Int",
    "    def __init__(out self, n: Int):",
    "        self.n = n",
    "    def __deinit__(deinit self):",
    "        print(\"del M\", self.n)",
    "def make(r: M) -> M:",
    "    return M(r.n + 10)",
    "def side(n: Int) -> Int:",
    "    print(\"side\", n)",
    "    return n"]

-- Scalars and a list are discarded, and stay usable.
#guard go [
  "def main():",
  "    var x: Int = 1",
  "    var l: List[Int] = [1, 2]",
  "    _: Int = 3",
  "    _: Int = x",
  "    _: List[Int] = l",
  "    _: Int = side(1) + side(2)",
  "    var _: Int = side(3)",
  "    print(x, len(l))"] == some (.finished ["side 1", "side 2", "side 3", "1 2"])

-- The discarded value dies after what its call last uses, as `_ = e`'s,
-- not after them, as a variable's would.
#guard go ["def main():", "    var b = M(1)", "    _: M = make(b)", "    print(\"end\")"] ==
  some (.finished ["del M 1", "del M 11", "end"])

#guard go ["def main():", "    var b = M(1)", "    var _: M = make(b)", "    print(\"end\")"] ==
  some (.finished ["del M 1", "del M 11", "end"])

-- A place, `p^` included, is neither copied nor moved.
#guard go ["def main():", "    var a = M(1)", "    _: M = a", "    var _: M = a", "    print(a.n)"] ==
  some (.finished ["1", "del M 1"])

#guard go ["def main():", "    var a = M(1)", "    _: M = a^", "    print(a.n)"] ==
  some (.finished ["1", "del M 1"])

-- Nothing is declared: the forms repeat, with and without a value.
#guard go ["def main():", "    _: M = M(1)", "    var _: M = M(2)", "    _: M", "    var _: M",
  "    _: M = M(3)", "    print(\"end\")"] ==
  some (.finished ["del M 1", "del M 2", "del M 3", "end"])

-- Inside a loop and its branches.
#guard go [
  "def main():",
  "    var i = 0",
  "    while i < 3:",
  "        if i == 1:",
  "            var _: M = M(i)",
  "            print(\"one\")",
  "        else:",
  "            _: M = M(i + 10)",
  "        i += 1",
  "    print(\"end\")"] ==
  some (.finished ["del M 10", "del M 1", "one", "del M 12", "end"])

-- The value must have the type.
#guard go ["def main():", "    print(\"before\")", "    _: Int = True", "    print(\"after\")"] ==
  some (.rejected ⟨"main", .typeMismatch .int .bool⟩)

#guard go ["def main():", "    var a = M(1)", "    var _: Int = a^"] ==
  some (.rejected ⟨"main", .typeMismatch .int (.struct "M")⟩)

-- An unknown type is reported before the value.
#guard go ["def main():", "    _: Nope = True"] ==
  some (.rejected ⟨"main", .unknownVariable "Nope"⟩)

#guard go ["def main():", "    var _: Nope"] ==
  some (.rejected ⟨"main", .unknownVariable "Nope"⟩)

-- A moved value may not be discarded.
#guard go ["def main():", "    var a = M(1)", "    var b = a^", "    _: M = a"] ==
  some (.rejected ⟨"main", .uninitializedUse (.var "a")⟩)

-- A read of `_` after any of them names no variable, and so does a bare
-- `var _`.
#guard go ["def main():", "    _: Int = 3", "    print(_)"] ==
  some (.rejected ⟨"main", .unknownVariable "_"⟩)

#guard go ["def main():", "    var _: Int = 5", "    print(_)"] ==
  some (.rejected ⟨"main", .unknownVariable "_"⟩)

#guard go ["def main():", "    var _: Int", "    print(_)"] ==
  some (.rejected ⟨"main", .unknownVariable "_"⟩)

#guard go ["def main():", "    var _", "    print(\"end\")"] ==
  some (.rejected ⟨"main", .unknownVariable "_"⟩)

#guard go ["def main():", "    var x = 1", "    ref _ = x", "    print(_)"] ==
  some (.rejected ⟨"main", .unknownVariable "_"⟩)

-- `ref _ = e` is `_ = e`: it takes any value, and repeats.
#guard go ["def main():", "    var x = 1", "    ref _ = x", "    ref _ = 5", "    var b = M(1)",
  "    ref _ = make(b)", "    print(x)"] ==
  some (.finished ["del M 1", "del M 11", "1"])

-- Only `_` may be followed by `: T`: after any other place a colon is a
-- syntax error.
#guard go ["def main():", "    var x = 1", "    x: += 2", "    print(x)"] == none

#guard go ["def main():", "    var x = 1", "    x: = 5", "    print(x)"] == none

#guard go ["def main():", "    var l: List[Int] = [1]", "    l[0]: = 3", "    print(l[0])"] == none

#guard go ["def main():", "    var x = 1", "    x:"] == none

-- The type may stand on the next line.
#guard (go ["def main():", "    var x = 1", "    x:", "    Int", "    print(x)"]).isSome

-- A typed discard puts no `_` in scope, so `_` as a type names no
-- variable.
#guard go ["def main():", "    _: Int = 1", "    var x: _ = 5", "    print(x)"] ==
  some (.rejected ⟨"main", .unknownVariable "_"⟩)

#guard go ["def main():", "    var _: Int = 1", "    var x: _ = 5", "    print(x)"] ==
  some (.rejected ⟨"main", .unknownVariable "_"⟩)

end MojoGrimoireTest.Parse.TypedDiscard
