import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the calls of overloaded functions and methods (#417): each call runs
the declaration that fits its arguments best, by the fewest implicit
conversions, then the fewest convention mismatches, then the fewest bound
parameters. Each result is the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.OverloadCalls

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The functions `f` with the parameters `a`, returning 1, and `b`,
returning 2, then `main`, whose body is `body`. -/
private def pair (a b : String) (body : List String) : List String :=
  [s!"def f({a}) -> Int:", "    return 1", s!"def f({b}) -> Int:", "    return 2",
   "def main():"] ++ body.map ("    " ++ ·)

/-- The struct `S`, not used by value, with an initializer of no
parameters, then `pair a b body`. -/
private def withS (a b : String) (body : List String) : List String :=
  ["struct S(Copyable):", "    var v: Int", "    def __init__(out self):",
   "        self.v = 0"] ++ pair a b body

private def prints (ls : List String) (out : String) : Bool :=
  runLines ls == some (.finished [out])

/-- A call of `f` in `main` that two declarations fit equally well. -/
private def ambiguousF : Option Outcome := some (.rejected ⟨"main", .ambiguousCall "f"⟩)

-- By type and by number of arguments.
#guard prints (pair "k: Int" "k: Bool" ["print(f(3), f(True))"]) "1 2"
#guard prints (pair "k: Int" "k: Int, j: Int" ["print(f(3), f(3, 4))"]) "1 2"
-- An `Int` place fits `read` better than `ref`; a literal fits `var`
-- better than `ref`, and a place `ref` better than `var`, which copies it.
#guard prints (pair "x: Int" "ref x: Int" ["var a = 5", "print(f(3), f(a))"]) "1 1"
#guard prints (pair "var x: Int" "ref x: Int" ["var a = 5", "print(f(3), f(a))"]) "1 2"
-- `mut` takes only a place that may change, and fits it better than `ref`.
#guard prints (pair "mut x: Int" "ref x: Int" ["var a = 5", "print(f(a), f(3))"]) "1 2"
-- A struct not used by value: a temporary fits `var` better than `read`,
-- and a place `read` better than `var`, and `read` better than `ref`.
#guard prints (withS "s: S" "var s: S" ["var a = S()", "print(f(S()), f(a))"]) "2 1"
#guard prints (withS "s: S" "ref s: S" ["var a = S()", "print(f(S()), f(a))"]) "1 1"
#guard prints (withS "var s: S" "ref s: S" ["var a = S()", "print(f(S()), f(a))"]) "1 2"
-- A transfer passes as a temporary.
#guard prints (pair "var x: List[Int]" "x: List[Int]"
  ["var l = List[Int]()", "print(f(l), f(l^))"]) "2 1"
-- None fits: no matching function.
#guard runLines (pair "x: Int, y: Bool" "x: Bool, y: Int" ["print(f(True, True))"]) ==
  some (.rejected ⟨"main", .noMatchingInit .unknown⟩)
#guard runLines (pair "mut x: Int" "mut x: Bool" ["print(f(3))"]) ==
  some (.rejected ⟨"main", .noMatchingInit .unknown⟩)
-- An argument with an error reports it first.
#guard runLines (pair "x: Int" "x: Bool" ["print(f(nope))"]) ==
  some (.rejected ⟨"main", .unknownVariable "nope"⟩)
#guard runLines (pair "k: Bool" "k: List[Int]" ["print(f([1, nope]))"]) ==
  some (.rejected ⟨"main", .unknownVariable "nope"⟩)
-- An argument's own error comes before the call's no match.
#guard runLines (["def g(x: Int) -> Int:", "    return x"] ++
  pair "k: List[Int]" "k: Bool" ["print(f(g(1, 2)))"]) ==
  some (.rejected ⟨"main", .arityMismatch "g" 1 2⟩)
-- A constant `Int` fits `read` better than `var`; any other `Int` value
-- fits both equally well, which is ambiguous (#761).
#guard prints (pair "x: Int" "var x: Int" ["print(f(3 + 4), f(-3), f(3 * 2 - 1))"]) "1 1 1"
#guard runLines (pair "x: Int" "var x: Int" ["var a = 5", "print(f(a + 1))"]) == ambiguousF
-- An `Int` element of an `Int` may change, whatever its variable, so a
-- `mut` parameter takes it, and rejects it when its variable may not.
#guard prints (pair "mut x: Int" "var x: Int" ["var a = 5", "print(f(a[0]))"]) "1"
#guard match runLines (pair "mut x: Int" "var x: Int" ["print(h(5))"] ++
    ["def h(a: Int) -> Int:", "    return f(a[0])"]) with
  | some (.rejected ⟨"h", .immutablePlace _⟩) => true
  | _ => false
-- A literal passed to an `Int` mismatches `var` as `read`: it is ambiguous.
#guard runLines (pair "x: Int" "var x: Int" ["print(f([3]))"]) == ambiguousF
-- A literal that fits a list and an array equally well is ambiguous.
#guard runLines (pair "k: List[Int]" "k: Array[Int, 2]" ["print(f([1, 2]))"]) == ambiguousF
-- An `Int` takes a literal of `Int`s of any length while a call is
-- resolved, so a literal fits a list and an `Int` equally well.
#guard runLines (pair "k: List[Int]" "k: Int" ["print(f([1, 2, 3]))"]) == ambiguousF
-- An ambiguous call types its arguments first, so an argument's own error
-- comes first, and the call's ambiguity before a later operand's error.
#guard runLines (["def g(x: Int) -> Int:", "    return x"] ++
  pair "x: Int" "var x: Int" ["print(f(g(1, 2)))"]) ==
  some (.rejected ⟨"main", .arityMismatch "g" 1 2⟩)
#guard runLines (pair "x: Int" "var x: Int" ["var a = 5", "print(f(a + 1) + nope)"]) == ambiguousF
-- A `ref` binding of an ambiguous call reports the ambiguity, not a
-- missing reference.
#guard runLines (pair "x: Int" "var x: Int" ["var a = 5", "ref r = f(a + 1)", "print(r)"]) ==
  ambiguousF
#guard prints (pair "k: List[Int]" "k: Bool" ["print(f([1, 2]))"]) "1"
-- An empty literal fits any list, and a literal of literals a list of
-- lists, as the forms of their elements give them.
#guard prints (pair "k: Bool" "k: List[Int]" ["print(f([]))"]) "2"
#guard prints (pair "k: Bool" "k: List[List[Int]]" ["print(f([[1], [2]]), f([[1], []]))"]) "2 2"
#guard prints (pair "k: Bool" "k: List[List[Int]]" ["print(f([[], [1]]), f([[], []]))"]) "2 2"
-- A call that returns a reference into what may change is a place that
-- may, which a `mut` parameter takes.
#guard prints (["def g(mut x: List[Int]) -> ref[x] List[Int]:", "    return x"] ++
  pair "mut k: List[Int]" "k: Bool" ["var a: List[Int] = [1]", "print(f(g(a)))"]) "1"
-- One that returns a reference into what may not change is a place too,
-- which a `ref` parameter takes before a `var` one copies it.
#guard prints (["def g(x: List[Int]) -> ref[x] List[Int]:", "    return x"] ++
  pair "ref k: List[Int]" "var k: List[Int]" ["var a: List[Int] = [1]", "print(f(g(a)))"]) "1"
-- A list that has its type fits that type alone.
#guard prints (pair "k: List[Int]" "k: Int" ["print(f(List[Int]()))"]) "1"
-- A method: `p.m(…)` that none fits is no matching method.
#guard runLines ["struct S:", "    var v: Int", "    def __init__(out self):",
  "        self.v = 0", "    def m(mut self) -> Int:", "        return 1",
  "    def m(mut self, k: Int) -> Int:", "        return 2", "def g(s: S) -> Int:",
  "    return s.m()", "def main():", "    var s = S()", "    print(g(s))"] ==
  some (.rejected ⟨"g", .noMatchingMethod "m"⟩)

-- Construction beside a synthesized initializer (#1405). A tie names
-- the initializer. An ill-typed element is diagnosed before selection.
private def construct (arg : String) (param := "x: List[Int]") : List String :=
  ["@fieldwise_init", "struct W(Copyable, Movable):", "    var n: Int",
   s!"    def __init__(out self, {param}):", "        self.n = 88",
   "def main():", s!"    var w = W({arg})", "    print(w.n)"]

#guard runLines (construct "[2]") == some (.rejected ⟨"main", .ambiguousCall "__init__"⟩)
#guard runLines (construct "[nope]") == some (.rejected ⟨"main", .unknownVariable "nope"⟩)

-- Both an immediate failure and a failed literal conversion after
-- selection report the declared type.
#guard runLines (construct "False") == some (.rejected ⟨"main", .noMatchingInit (.struct "W")⟩)
#guard runLines (construct "[3, 4]" "ref x: List[Int]") ==
  some (.rejected ⟨"main", .noMatchingInit (.struct "W")⟩)

-- Re-inferring the argument after every choice doubles the work at
-- each level when the next call sits in a subscript.
private def nestedInit (n : Nat) : String :=
  (List.range n).foldl (fun arg _ => "W(xs[n(" ++ arg ++ ")])") "W(0)"

private def indexedInit (binding : String) (depth := 20) : List String :=
  ["@fieldwise_init", "struct W(Copyable, Movable):", "    var n: Int",
   "    def __init__(out self, flag: Bool):", "        self.n = 1",
   "def n(w: W) -> Int:", "    return w.n", "def main():", "    var xs" ++ binding,
   "    var w = " ++ nestedInit depth, "    print(w.n)"]

#guard prints (indexedInit ": List[Int] = [0]") "0"
private def getter : List String :=
  ["@fieldwise_init", "struct S(Copyable, Movable):", "    var n: Int",
   "    def __getitem__(self, i: Int) -> Int:", "        return self.n"]

-- Exercise deep getter inference independently of the cost of checking
-- nested getters. A short run also checks the value read.
#guard prints (getter ++ indexedInit " = S(0)" 3) "0"
#guard parseSubset ("\n".intercalate (getter ++ indexedInit " = S(0)")) matches .ok _
#guard parseSubset ("\n".intercalate (getter ++
  ["@fieldwise_init", "struct W(Copyable, Movable):", "    var n: Bool",
   "    def __init__(out self, ref flag: Int):", "        self.n = False",
   "def n(w: W) -> Int:", "    return 0", "def main():", "    var xs = S(0)",
   "    var w = " ++ nestedInit 20, "    print(w.n)"])) matches .ok _

-- Even when the first argument prevents selection, the extra argument
-- has already been inferred.
#guard runLines (construct ((List.range 20).foldl
  (fun arg _ => "nope, W(" ++ arg ++ ")") "1") "flag: Bool") ==
  some (.rejected ⟨"main", .unknownVariable "nope"⟩)

end MojoGrimoireTest.Parse.OverloadCalls
