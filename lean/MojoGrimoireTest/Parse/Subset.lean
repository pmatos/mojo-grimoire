import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the check of the constructs outside the subset (#180), such as a
reversed range; of string literals, outside it beyond `print` until #238;
and of `break` and `continue`, outside it until #276. The driver reports
such a program as `outside the subset: line N: MESSAGE` with exit 3, at the
line where the statement that holds the first construct starts, in the
order of the file, and a free function with an `out` parameter named
`self` at its declaration.
-/

namespace MojoGrimoireTest.Parse.Subset

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- Why the driver does not read the program whose lines are `ls`. -/
private def readError (ls : List String) : Option ReadError :=
  match readLines ls with
  | .error e => some e
  | .ok _ => none

/-- Whether the program whose lines are `ls` is outside the subset as the
construct `m`, at the line `n`. -/
private def outside (ls : List String) (n : Nat) (m : String) : Bool :=
  readError ls == some (.outside ⟨n, m⟩)

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match readLines ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- Whether `main` of the program of the lines `ls` is rejected with `e`. -/
private def rejects (ls : List String) (e : CheckError) : Bool :=
  runLines ls == some (.rejected ⟨"main", e⟩)

/-- A member of a String that the model lacks. -/
private def findMember : String := outsideStringMember "find"

/-- A struct and a function, on lines 1 to 5, then `main`, on line 6,
whose body is `body`, from line 7. -/
private def inMain (body : List String) : List String :=
  ["@fieldwise_init", "struct P(Copyable):", "    var x: Int",
   "def f(x: Int) -> Int:", "    return x",
   "def main():"] ++ body.map ("    " ++ ·)

-- String literals are in the subset (#238): in `print`, in parentheses, a
-- declaration, a call, a list printed, an index, a condition or a returned
-- value. Docstrings are skipped.
#guard runLines (inMain ["\"\"\"Docs.\"\"\"", "print(\"a\", (\"b\"), 1)"]) ==
  some (.finished ["a b 1"])
#guard runLines (inMain ["var s = \"a\""]) == some (.finished [])
#guard outside (inMain ["for i in [1, 2]: var s = \"a\""]) 7 outsideFor
#guard outside (inMain ["for i in \"abc\": pass"]) 7 outsideFor
#guard outside (inMain ["var xs: List[Int] = [1]", "for i in xs: print(reversed(range(1)))"]) 8
  outsideRange
#guard outside (inMain ["for i in f(\"a\"): pass"]) 7 outsideFor
#guard outside (inMain ["for i in P(3).x: pass"]) 7 outsideFor
#guard outside (inMain ["for i in len(3).x: pass"]) 7 outsideFor
#guard outside (inMain ["for i in range(3).end: pass"]) 7 outsideFor
#guard outside (inMain ["var n = P(3).x", "for i in n: pass"]) 7
  "a field, element or method of a call that returns a value"
#guard outside (inMain ["for i in range(P(3).x): pass"]) 7
  "a field, element or method of a call that returns a value"
#guard outside ["@fieldwise_init", "struct List(Copyable):", "    var n: Int",
  "def main():", "    for i in List[Int](): pass"] 5 (outsideShadow "List")
#guard outside (inMain ["var xs = [1]", "print(reversed(range(1)))", "for i in xs: pass"]) 8
  outsideRange
#guard outside (inMain ["var r = range(2)", "for i in r: print(reversed(range(1)))"]) 8
  outsideRange
#guard rejects (inMain ["for i in range(\"a\"): pass"]) (.noMatchingInit (RangeType.mk .zero .int).ty)
#guard rejects (inMain ["var p = P(\"a\")"]) (.noMatchingInit (.struct "P"))
#guard rejects (inMain ["print(f(\"a\"))"]) (.typeMismatch .int (.str "a"))
#guard runLines (inMain ["print([\"a\"])"]) == some (.finished ["[a]"])
#guard rejects (inMain ["var xs: List[Int] = [1]", "print(xs.pop(\"a\"))"]) (.noMatchingMethod "pop")
#guard rejects (inMain ["var xs: List[Int] = [1]", "xs[\"a\"] = 2"]) (.noMatchingMethod "__getitem__")
#guard runLines (inMain ["while \"a\" == \"b\":", "    pass"]) == some (.finished [])
#guard runLines ["def g() -> Int:", "    return len(\"ab\")", "def main():", "    pass"] ==
  some (.rejected ⟨"g", .ambiguousStringLength⟩)

-- Ranges can be stored, or supplied directly to a list (#239).
#guard runLines (inMain ["print(List[Int](range(f(1), 3)))"]) == some (.finished ["[1, 2]"])
-- A free function with an `out` parameter named `self`: the compiler reads
-- it as an out parameter, so the specification leaves the form out.
#guard outside ["def f(out self: Int):", "    self = 1", "def main():", "    print(1)"]
  1 outsideOutSelf
#guard runLines (inMain ["var r = range(3)", "print(r.end)"]) == some (.finished ["3"])
#guard runLines (inMain ["var r = range(3)", "print(len(r))"]) == some (.finished ["3"])
#guard runLines (inMain ["var r = range(3)", "print(r.__len__())"]) == some (.finished ["3"])
#guard outside (inMain ["var r = range(3)", "var n = r.__len__"]) 8 outsideRange
#guard outside (inMain ["var r: range = range(3)"]) 7 outsideRange
#guard runLines (inMain ["print(len(range(3)))"]) == some (.finished ["3"])
#guard outside (inMain ["print(reversed(range(3)))"]) 7 outsideRange

-- Passing a mutable range field beside a length is allowed in both
-- positions and in all three ways to call a function.
private def rangeArguments (params args : String) (message : Option String := none) : Bool :=
  let check := fun lines n => match message with
    | none => runLines lines == some (.finished [])
    | some m => outside lines n m
  let f := ["def change(" ++ params ++ "):", "    y = n"]
  let method := ["@fieldwise_init", "struct Setter(Copyable):", "    var x: Int",
    "    def change(self, " ++ params ++ "):", "        y = n"]
  let entry := ["def main():", "    var r = range(4)"]
  check (f ++ entry ++ ["    change(" ++ args ++ ")"]) 5 &&
    check (f ++ entry ++ ["    var invoke = change", "    invoke(" ++ args ++ ")"]) 6 &&
    check (method ++ entry ++ ["    var s = Setter(1)", "    s.change(" ++ args ++ ")"]) 9

#guard rangeArguments "n: Int, mut y: Int" "len(r), r.end"
#guard rangeArguments "mut y: Int, n: Int" "r.end, len(r)"
#guard rangeArguments "n: Int, mut y: Int" "reversed(r), r.end" outsideRange
#guard rangeArguments "mut y: Int, n: Int" "r.end, reversed(r)" outsideRange

-- For two excluded arguments the first wins, even when it is the
-- parameter's annotation that puts the argument outside the subset.
#guard rangeArguments "y: range, n: Int" "r, r.dtype" outsideRange
#guard rangeArguments "n: Int, y: range" "r.dtype, r" "the compile-time member `dtype`"
#guard rejects (inMain ["var xs = List[Int](range(3), 4)"]) (.noMatchingInit (.list .int))
#guard rejects (inMain ["var xs = List[Int](range(range(3)))"]) (.noMatchingInit (.list .int))
#guard rejects (inMain ["var xs = List[Int](range(\"a\"))"]) (.noMatchingInit (.list .int))
#guard rejects (inMain ["var x = f(1) + range(2)"]) (.typeMismatch .int (RangeType.mk .zero .int).ty)

-- The line is where the statement that holds the construct starts: in an
-- `if`'s condition, a block, an `elif`, an `else`, a `while`, a block on the
-- line of its `:`, and a statement that goes on over several lines.
#guard runLines (inMain ["if len(range(2)) == 2:", "    print(1)"]) == some (.finished ["1"])
#guard outside (inMain ["if reversed(range(2)):", "    pass"]) 7 outsideRange
#guard outside (inMain ["if True:", "    pass", "elif reversed(range(1)):", "    pass"]) 9
  outsideRange
#guard outside (inMain ["if True:", "    pass", "elif False:", "    pass", "else:",
  "    var s = reversed(range(1))"]) 12 outsideRange
#guard outside (inMain ["var i = 0", "while i < 1:", "    i += 1", "    print(reversed(range(1)))"])
  10 outsideRange
#guard runLines (inMain ["if True: var r = len(range(1))"]) == some (.finished [])
#guard outside (inMain ["if True: var r = reversed(range(1))"]) 7 outsideRange
#guard outside (inMain ["print(1,", "  reversed(range(1)))"]) 7 outsideRange

-- The first construct in the order of the file is reported: in a method
-- before `main`, or in a destructor that a struct declares before its
-- initializer.
#guard outside ["struct S(Movable):", "    var n: Int", "    def m(self) -> Int:",
  "        return reversed(range(1))", "    def __init__(out self):",
  "        self.n = String(1).find(String(2))", "def main():", "    print(String(1).find(String(2)))"] 4 outsideRange
#guard outside ["def main():", "    print(1)", "struct S(Movable):", "    var n: Int",
  "    def __deinit__(deinit self):", "        print(String(1).find(String(2)))",
  "    def __init__(out self):", "        self.n = reversed(range(1))"] 6 findMember
-- A length in those positions leaves the other as the first exclusion.
#guard outside ["struct S(Movable):", "    var n: Int", "    def m(self) -> Int:",
  "        return len(range(1))", "    def __init__(out self):",
  "        self.n = String(1).find(String(2))", "def main():", "    print(reversed(range(1)))"] 6 findMember
#guard outside ["def main():", "    print(1)", "struct S(Movable):", "    var n: Int",
  "    def __deinit__(deinit self):", "        print(String(1).find(String(2)))",
  "    def __init__(out self):", "        self.n = len(range(1))"] 6 findMember
-- Whatever other error the program has, before the construct or after it.
#guard outside (inMain ["print(nope)", "var s = reversed(range(1))", "var t: Int = True"]) 8
  outsideRange
-- A syntax error anywhere comes first, since the program is parsed whole.
#guard readError (inMain ["var s = reversed(range(1))", "var = 1"]) ==
  some (.syntax ⟨8, "expected a name"⟩)

-- A variable or a parameter named `print` makes the `print` statement a
-- call of it: the checker reports that an `Int` cannot be called (#176).
#guard rejects (inMain ["var print = 5", "print(\"a\")"]) (.missingMethod .int "__call__")
#guard runLines ["def g(print: Int):", "    print(\"a\")", "def main():", "    g(1)"] ==
  some (.rejected ⟨"g", .missingMethod .int "__call__"⟩)
#guard rejects (inMain ["var print = 5", "print(1)"]) (.missingMethod .int "__call__")
-- A variable is in scope after its declaration in its block only.
#guard runLines (inMain ["print(\"a\")", "var print = 5"]) == some (.finished ["a"])
#guard runLines (inMain ["if True:", "    var print = 5", "print(\"a\")"]) ==
  some (.finished ["a"])

-- A variable, a parameter, a struct or a function named `range` hides the
-- standard library's: the call is the program's own (#176).
#guard rejects (inMain ["var range = 5", "var x = range(3)"]) (.missingMethod .int "__call__")
#guard runLines ["def g(range: Int) -> Int:", "    return range(1)", "def main():",
  "    print(g(1))"] == some (.rejected ⟨"g", .missingMethod .int "__call__"⟩)
#guard runLines ["def main():", "    print(range(3))", "def range(n: Int) -> Int:",
  "    return n"] == some (.finished ["3"])
#guard runLines ["@fieldwise_init", "struct range(Copyable):", "    var n: Int", "def main():",
  "    var r = range(3)", "    print(r.n)"] == some (.finished ["3"])
-- A destructor's body has `self` alone in scope, as the checker gives it,
-- whatever parameters it declares.
#guard outside ["struct Foo:", "    var x: Int", "    def __init__(out self):", "        self.x = 1",
  "    def __deinit__(deinit self, range: Int):", "        var y = reversed(range(2))", "def main():",
  "    var f = Foo()"] 6 outsideRange
#guard readError ["struct Foo:", "    var x: Int", "    def __init__(out self):",
  "        self.x = 1", "    def __deinit__(deinit self, print: Int):", "        print(\"bye\")",
  "def main():", "    var f = Foo()"] == none
-- A variable hides it after its declaration in its block, not in its own
-- initializer nor after the block.
#guard runLines (inMain ["print(len(range(3)))", "var range = 5"]) == some (.finished ["3"])
#guard runLines (inMain ["var range = len(range(3))", "print(range)"]) == some (.finished ["3"])
#guard outside (inMain ["print(reversed(range(3)))", "var range = 5"]) 7 outsideRange
#guard outside (inMain ["var range = reversed(range(3))"]) 7 outsideRange
#guard runLines (inMain ["if True:", "    var range = 5", "var x = range(3)", "print(x.end)"]) ==
  some (.finished ["3"])

-- The suite programs that the ruling of 2026-11-21 on #180 removed, since
-- the suite cannot compare exit 3. The compiler rejects each one: the first
-- two as `noMatchingInit`, "no matching function in call to 'range'", and
-- the others as `noMatchingMethod`, "no matching method in call to
-- '__getitem__'" and "… 'pop'". The nested range returns in #239, the
-- string literals in #238.
#guard rejects ["def main():", "    var xs = List[Int](range(\"a\"))", "    print(len(xs))"]
  (.noMatchingInit (.list .int))
#guard rejects ["def main():", "    var xs = List[Int](range(range(3)))", "    print(len(xs))"]
  (.noMatchingInit (.list .int))
#guard rejects ["def main():", "    var xs: List[Int] = [5, 6]", "    print(xs[\"a\"])"]
  (.noMatchingMethod "__getitem__")
#guard rejects ["def main():", "    var xs: List[Int] = [5, 6]", "    print(xs.pop(\"a\"))"]
  (.noMatchingMethod "pop")

-- `break` and `continue` are statements (#276): the first leaves the
-- innermost loop and the second goes on to its next test, also on the line
-- of a block's `:`, and either may end with `;`. The pin prints the same.
#guard runLines (inMain ["var i = 0", "while i < 3:", "    i += 1", "    if i == 2:",
  "        continue", "    print(i)"]) == some (.finished ["1", "3"])
#guard runLines (inMain ["while True: break", "print(1)"]) == some (.finished ["1"])
#guard runLines (inMain ["var i = 0", "while i < 3:", "    i += 1", "    if i == 2: continue",
  "    print(i)"]) == some (.finished ["1", "3"])
#guard runLines (inMain ["var i = 0", "while True:", "    i += 1", "    if i == 3: break;",
  "print(i)"]) == some (.finished ["3"])
-- Outside any loop, either is rejected as `notInLoop`, with the missing
-- returns and before the other errors of the flow phase.
#guard rejects (inMain ["break"]) (.notInLoop "break")
#guard runLines (inMain ["if True:", "    pass", "else:", "    continue"]) == some (.finished [])
#guard rejects (inMain ["if False:", "    pass", "else:", "    continue"]) (.notInLoop "continue")
-- A construct outside the subset still excludes the program beside them.
#guard outside (inMain ["var s = reversed(range(1))", "while True:", "    break"]) 7 outsideRange
#guard outside (inMain ["while True:", "    if reversed(range(1)): break"]) 8 outsideRange
-- A syntax error anywhere comes first, and nothing may follow either on
-- its line but a `;`, as after any simple statement: `;;` is a syntax
-- error, as the compiler fails to parse it.
#guard readError (inMain ["while True:", "    break", "var = 1"]) ==
  some (.syntax ⟨9, "expected a name"⟩)
#guard readError (inMain ["while True:", "    break 1"]) ==
  some (.syntax ⟨8, "expected the end of the line"⟩)
#guard match readError (inMain ["while True:", "    break;;"]) with
  | some (.syntax e) => e.line == 8
  | _ => false
-- As names, both are keywords: the compiler fails to parse `var break = 1`
-- ("unexpected token in expression") and a parameter named `continue`
-- ("expected argument name"), and the model reads each as a syntax error.
#guard readError (inMain ["var break = 1", "print(break)"]) ==
  some (.syntax ⟨7, "`break` is a keyword"⟩)
#guard readError ["def g(continue: Int):", "    pass", "def main():", "    g(1)"] ==
  some (.syntax ⟨1, "`continue` is a keyword"⟩)
#guard readError (inMain ["var x = 1", "print(x + continue)"]) ==
  some (.syntax ⟨8, "`continue` is a keyword"⟩)
-- So are a function and a field of either name, which the compiler fails to
-- parse ("'break' cannot be used as a function name in this context",
-- "expected name for 'var' declaration").
#guard readError ["def break() -> Int:", "    return 1", "def main():", "    print(1)"] ==
  some (.syntax ⟨1, "`break` is a keyword"⟩)
#guard readError ["struct S(Movable):", "    var break: Int", "def main():", "    pass"] ==
  some (.syntax ⟨2, "`break` is a keyword"⟩)
-- The programs of #268, which the pin builds and runs: the first prints
-- `3`, and the second `1`, `2`, `4` and `5`.
#guard runLines ["def main():", "    var i = 0", "    while i < 5:", "        i += 1",
  "        if i == 3:", "            break", "    print(i)"] == some (.finished ["3"])
#guard runLines ["def main():", "    var i = 0", "    while i < 5:", "        i += 1",
  "        if i == 3:", "            continue", "        print(i)"] ==
  some (.finished ["1", "2", "4", "5"])

/-- A struct with a method named `k`, which another method calls, then
`main`, which calls both. -/
private def keywordMethod (k : String) : List String :=
  ["struct S(Movable):", "    var n: Int", "    def __init__(out self):", "        self.n = 1",
   s!"    def {k}(self) -> Int:", "        return self.n", "    def other(self) -> Int:",
   s!"        return self.{k}() + 1", "def main():", "    var s = S()", s!"    print(s.{k}())",
   "    print(s.other())"]

-- The compiler reads a method's name in a struct and the name after `.`
-- with `allowKeyword`, so every keyword, `break` and `continue` included,
-- may be either (#268, #278). On the pin, each of them names a method that
-- `s.k()` and `self.k()` call, and `s.k` on a struct without such a member
-- is "'S' value has no attribute 'k'". A method whose body uses the keyword
-- of its name is the suite program `structs/method_named_keyword`.
-- `mut`, `out`, `deinit` and `raises` are not keywords (#78), but each is
-- reserved where a convention or effect stands, so they are listed too.
private def methodKeywords : List String := keywords ++ ["mut", "out", "deinit", "raises"]
#guard methodKeywords.all fun k => runLines (keywordMethod k) == some (.finished ["1", "2"])
#guard methodKeywords.all fun k =>
  rejects ["@fieldwise_init", "struct S(Movable):", "    var n: Int", "def main():",
    "    var s = S(1)", s!"    print(s.{k})"] (.unknownAttribute "S" k)
-- A function, a variable and a field still may not be named after a
-- keyword. The pin fails to parse each: "'pass' cannot be used as a
-- function name in this context", "unexpected token in expression" and
-- "expected name for 'var' declaration".
#guard readError (inMain ["var pass = 1", "print(pass)"]) ==
  some (.syntax ⟨7, "`pass` is a keyword"⟩)
#guard readError ["def pass() -> Int:", "    return 1", "def main():", "    print(1)"] ==
  some (.syntax ⟨1, "`pass` is a keyword"⟩)
#guard readError ["struct S(Movable):", "    var True: Int", "def main():", "    pass"] ==
  some (.syntax ⟨2, "`True` is a keyword"⟩)

-- A free function, a struct and a field cannot bind the discard pattern
-- (#770). A method can be called `_`, just as it can be called `break`.
#guard readError ["def _() -> Int:", "    return 7", "def main():", "    print(_())"] ==
  some (.syntax ⟨1, "expected a name"⟩)
#guard readError ["def _() -> Int:", "    return 7", "def main():", "    print(_)"] ==
  some (.syntax ⟨1, "expected a name"⟩)
#guard readError ["@fieldwise_init", "struct _(Movable):", "    var v: Int", "def main():",
  "    var s = _(1)", "    print(s.v)"] == some (.syntax ⟨2, "expected a name"⟩)
#guard readError ["@fieldwise_init", "struct S(Movable):", "    var _: Int", "def main():",
  "    var s = S(1)", "    print(s._)"] == some (.syntax ⟨3, "expected a name"⟩)
#guard readError ["struct S: var i: Int; var _: Bool", "def main():", "    pass"] ==
  some (.syntax ⟨1, "expected a name"⟩)
#guard runLines ["@fieldwise_init", "struct S(Movable):", "    var v: Int",
  "    def _(self) -> Int:", "        return self.v", "def main():",
  "    var s = S(1)", "    print(s._())"] == some (.finished ["1"])

end MojoGrimoireTest.Parse.Subset
