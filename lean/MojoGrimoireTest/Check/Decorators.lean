import MojoGrimoire.Parse.Infer
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of decorators (#1819): what they accept, which error comes first, the
recursion of functions that are always inlined, exported functions, and the
round trip. Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/small-forms/` records it.
-/

namespace MojoGrimoireTest.Check.Decorators

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What a program does: it runs, is rejected with an error at a place, or is
not read. -/
private inductive Verdict where
  | ran (o : Outcome)
  | rejected (r : Rejection)
  | unread

/-- What the program of the lines `ls` does. -/
private def verdict (ls : List String) : Verdict :=
  match parseSubset ("\n".intercalate ls ++ "\n") with
  | .error _ => .unread
  | .ok prog => match checkProgram prog with
    | .error r => .rejected r
    | .ok () => .ran (run prog 100000)

/-- Whether the program of the lines `ls` prints `out`. -/
private def prints (ls out : List String) : Bool :=
  match verdict ls with
  | .ran o => o == .finished out
  | _ => false

/-- The error that rejects the program of the lines `ls`. -/
private def rejection (ls : List String) : Option CheckError :=
  match verdict ls with
  | .rejected r => some r.error
  | _ => none

/-- A function `f1` that has the decorators `ds`, and a call of it. -/
private def onFunction (ds : List String) : List String :=
  ds ++ ["def f1(n: Int) -> Int:", "    return n + 1", "def main():", "    print(f1(3))"]

/-- A struct `S1` that has the decorators `ds`, and a value of it. -/
private def onStruct (ds : List String) : List String :=
  ds ++ ["struct S1:", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n",
    "def main():", "    print(S1(4).n)"]

-- An inline level changes nothing in what a program does.
#guard [["@always_inline"], ["@always_inline()"], ["@always_inline(\"nodebug\")"], ["@no_inline"],
    ["@inline(.always)"], ["@inline(.nodebug)"], ["@inline(.never)"], ["@inline(.automatic)"],
    ["@inline(InlineLevel.never)"], ["@always_inline(", "    \"nodebug\",", ")"], ["@no_inline", "", "# text"],
    ["@deprecated(\"use f2\")"], ["@deprecated(use=main)"], ["@doc_hidden"], ["@export"],
    ["@export(\"abc\")"]].all fun ds => prints (onFunction ds) ["4"]

-- Two levels on one function are the same level.
#guard prints (onFunction ["@inline(.never)", "@no_inline"]) ["4"]
#guard prints (onFunction ["@always_inline", "@always_inline"]) ["4"]
#guard [["@always_inline", "@no_inline"], ["@always_inline(\"nodebug\")", "@always_inline"],
    ["@inline(.automatic)", "@always_inline"]].all fun ds => rejection (onFunction ds) matches some (.invalidDecorator _)

-- Wrong arguments.
#guard [["@always_inline(\"foo\")"], ["@always_inline(3)"], ["@always_inline(level=\"nodebug\")"],
    ["@no_inline()"], ["@inline"], ["@inline(\"always\")"], ["@inline(.always, .never)"], ["@deprecated"],
    ["@deprecated(3)"], ["@deprecated(use=nosuch)"], ["@export(3)"], ["@staticmethod"], ["@implicit"],
    ["@parameter"]].all fun ds =>
  rejection (onFunction ds) matches some (.invalidDecorator _)
#guard rejection (onFunction ["@inline(.nosuch)"]) == some (.unknownAttribute "InlineLevel" "nosuch")
#guard rejection (onFunction ["@doc_hidden(\"a\")"]) matches some (.arityMismatch ..)

-- An unknown decorator is an unknown name, and one that is something else is
-- no decorator. The error of a known one comes first, and the last of two.
#guard rejection (onFunction ["@nosuch"]) == some (.unknownVariable "nosuch")
#guard rejection (onFunction ["@Int"]) matches some (.invalidDecorator _)
#guard rejection (onFunction ["@no_inline()", "@nosuch"]) matches some (.invalidDecorator _)
#guard rejection (onFunction ["@inline(.nosuch)", "@no_inline()"]) matches some (.invalidDecorator _)
#guard rejection (onFunction ["@no_inline()", "@inline(.nosuch)"]) matches some (.unknownAttribute ..)

-- A known decorator belongs to the signature, which an earlier body that
-- calls the function resolves, and an unknown one to the body.
#guard rejection (["def f0() -> Int:", "    var n = f1(1)", "    return \"a\""] ++ onFunction ["@no_inline()"])
  matches some (.invalidDecorator _)
#guard rejection (["def f0() -> Int:", "    var n = f1(1)", "    return \"a\""] ++ onFunction ["@nosuch"])
  matches some (.typeMismatch ..)

-- What a struct, a trait, a field and a constant may have.
#guard [["@doc_hidden"], ["@deprecated(\"a\")"], ["@align(8)"]].all fun ds => prints (onStruct ds) ["4"]
#guard [["@align(3)"], ["@align(0)"], ["@align"], ["@deprecated"], ["@register_passable"]].all fun ds =>
  rejection (onStruct ds) matches some (.invalidDecorator _)
#guard rejection (onStruct ["@always_inline"]) == some (.unknownVariable "always_inline")
#guard rejection (onStruct ["@fieldwise_init", "@align(8)", "@fieldwise_init"]) matches some (.duplicate _)
#guard prints ["@align(8)", "@fieldwise_init", "struct S1:", "    @doc_hidden", "    var n: Int",
  "def main():", "    print(S1(3).n)"] ["3"]
#guard prints ["@deprecated(\"a\")", "trait P1:", "    def f(self):", "        ...", "def main():", "    print(1)"] ["1"]
#guard rejection ["@doc_hidden", "trait P1:", "    def f(self):", "        ...", "def main():", "    print(1)"] matches some (.invalidDecorator _)

-- A method, an initializer and a destructor.
#guard prints ["struct S1:", "    var n: Int", "    @always_inline", "    @implicit",
    "    def __init__(out self, n: Int):", "        self.n = n", "    @staticmethod", "    @no_inline",
    "    def f(n: Int) -> Int:", "        return n * 2", "    @always_inline", "    def __deinit__(deinit self):",
    "        print(\"del\", self.n)", "def main():", "    var s: S1 = 4", "    print(S1.f(s.n))"] ["del 4", "8"]
#guard ["    def __init__(out self):", "    def m(self):", "    def __deinit__(deinit self):"].all fun head =>
  rejection ["struct S1:", "    @no_inline()", head, "        pass", "def main():", "    print(1)"]
    matches some (.invalidDecorator _)

/-- `f1` with the decorators `a` and `f2` with `b`, which call each other. -/
private def circle (a b : List String) (call : String) : List String :=
  a ++ ["def f1(n: Int) -> Int:", "    if n < 1:", "        return 0", "    return f2(n - 1)"] ++
    b ++ ["def f2(n: Int) -> Int:", "    return f1(n)", "def main():", "    print(" ++ call ++ ")"]

-- Functions that are always inlined and call each other in a circle are an
-- error when `main` reaches them, and one that is not inlined breaks it.
#guard rejection (circle ["@always_inline"] ["@inline(.nodebug)"] "f1(3)") matches some (.inlinedRecursion _)
#guard prints (circle ["@always_inline"] [] "f1(3)") ["0"]
#guard prints (circle ["@always_inline"] ["@always_inline"] "1") ["1"]
#guard rejection ["struct S1:", "    var n: Int", "    @always_inline", "    def __init__(out self, n: Int):",
    "        self.n = n", "        if n > 0:", "            print(S1(n - 1).n)",
    "    def __init__(out self, a: Int, b: Int):", "        self.n = a", "def main():", "    print(S1(2).n)"]
  matches some (.inlinedRecursion _)
#guard rejection ["@always_inline", "def f1[X: Intable](x: X, n: Int) -> Int:", "    if n < 1:", "        return 0",
    "    return f1(x, n - 1)", "def main():", "    print(f1(1, 2))"] matches some (.inlinedRecursion _)

-- An exported function is instantiated though nothing calls it, and its
-- symbol is its own.
#guard rejection ["@export", "def f1(n: Int) -> Int:", "    var a: Array[Int, 2] = [1, 2]", "    return a[5]",
  "def main():", "    print(1)"] matches some (.constantIndexOutOfBounds ..)
#guard rejection ["@export(\"a\")", "def f1():", "    pass", "@export(\"a\")", "def f2():", "    pass",
  "def main():", "    print(1)"] == some (.duplicate "a")

-- Left outside: the evaluator's form, and decorators that change what may be
-- used or destroyed.
#guard ["@always_inline(\"builtin\")", "@unavailable(\"a\")", "@stable(since=\"1.0\")"].all fun d =>
  verdict (onFunction [d]) matches .unread

/-- Whether the program of the lines `ls` prints as those lines, and comes
back from its text. -/
private def printsAs (ls : List String) : Bool :=
  match parseRaw ("\n".intercalate ls) with
  | .ok p => p.print == "\n".intercalate ls ++ "\n" && p.roundTrips
  | .error _ => false

#guard printsAs ["@deprecated(use=S1)", "@always_inline(\"nodebug\")", "def f1():", "    pass", "",
  "@align(8)", "struct S1:", "    var n: Int", "    @no_inline", "    def __init__(out self: S1):", "        self.n = 1",
  "    @implicit", "    @inline(.never)", "    def __init__(out self: S1, n: Int):", "        self.n = n",
  "    @staticmethod", "    @export(\"abc\")", "    def f():", "        pass",
  "    @always_inline", "    def __deinit__(deinit self: S1):", "        pass", "",
  "def main():", "    f1()"]

end MojoGrimoireTest.Check.Decorators
