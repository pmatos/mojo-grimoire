import MojoGrimoire.Parse.Subset
import MojoGrimoire.Print.Source
import MojoGrimoire.Interp.Run

/-!
Tests of views, the `Span`s that contiguous slices of lists, arrays and
views give (#1225): their elements, what keeps their list alive, which
changes invalidate them, assignment, and the type of a parameter, a result
and a variable. Each verdict is the pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Parse.Views

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp
  MojoGrimoire.Print

private def source (body before : List String) : String :=
  "\n".intercalate (before ++ ["def main():", "    var xs: List[Int] = [1, 2, 3]"] ++
    body.map ("    " ++ ·)) ++ "\n"

/-- Parses and runs the program, as the driver does; a syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (body before : List String) : Option Outcome :=
  match parseSubset (source body before) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body out : List String) (before : List String := []) : Bool :=
  outcome body before == some (.finished out)

/-- Whether the program is rejected in `f` with an error that `e` accepts. -/
private def rejects (body : List String) (e : CheckError → Bool) (before : List String := [])
    (f : Name := "main") : Bool :=
  match outcome body before with
  | some (.rejected r) => r.decl == f && e r.error
  | _ => false

private def outside (body : List String) (before : List String := []) : Bool :=
  (outcome body before).isNone

private def roundTrip (body : List String) (before : List String := []) : Bool :=
  match parseRaw (source body before) with
  | .ok prog => prog.roundTrips
  | .error _ => false

-- A view shows the elements of its list, which it changes through it.
#guard prints ["print(xs[0:2])", "print(xs[:])", "print(xs[3:])"] ["[1, 2]", "[1, 2, 3]", "[]"]
#guard prints ["var a = xs[1:]", "a[0] = 9", "print(len(a), a[1:])", "print(xs)"]
  ["2 [3]", "[1, 9, 3]"]
#guard prints ["for ref x in xs[1:]:", "    x += 1", "print(xs)"] ["[1, 3, 4]"]
#guard prints ["var n: Array[Int, 3] = [4, 5, 6]", "var a = n[0:2]", "a[1] = 7", "print(a)", "print(n)"]
  ["[4, 7]", "[4, 7, 6]"]
-- The bounds are neither adjusted nor counted from the end.
#guard outcome ["print(xs[0:4])"] [] == some (.failed .indexOutOfBounds [])
#guard outcome ["var k = -1", "print(xs[k:])"] [] == some (.failed .indexOutOfBounds [])

-- A change of the list's length invalidates its views, and so does a new
-- list. A new view, or a changed element, does not.
#guard rejects ["var a = xs[0:]", "xs.append(4)", "print(a)"] (· matches .invalidatedReference ..)
#guard rejects ["var a = xs[0:]", "xs = [4]", "print(a)"] (· matches .invalidatedReference ..)
#guard prints ["var a = xs[0:]", "xs[0] = 5", "print(a)"] ["[5, 2, 3]"]
#guard prints ["var a = xs[0:]", "xs.append(4)", "a = xs[2:]", "print(a)"] ["[3, 4]"]

-- Two views of one list alias when one of them can change it.
#guard rejects ["f(xs[0:1], xs[1:2])"] (· matches .argumentExclusivity ..)
  ["def f(a: Span[Int, _], b: Span[Int, _]):", "    print(a, b)"]
#guard prints ["f(xs)"] ["[1] [2, 3]"]
  ["def g(a: Span[Int, _], b: Span[Int, _]):", "    print(a, b)",
   "def f(xs: List[Int]):", "    g(xs[:1], xs[1:])"]

-- A parameter, a result and a variable of the type of a view.
#guard prints ["print(f(xs), f(xs[1:]))"] ["3 2"]
  ["def f(s: Span[Int, _]) -> Int:", "    return len(s)"]
#guard prints ["var a = tail(xs)", "a[0] = 7", "print(xs)"] ["[1, 7, 3]"]
  ["def tail(s: Span[Int, _]) -> Span[Int, s.origin]:", "    return s[1:]"]
#guard prints ["print(tail(xs))"] ["[2, 3]"]
  ["def tail(xs: List[Int]) -> Span[Int, origin_of(xs[0])]:", "    return xs[1:]"]
#guard rejects ["print(f())"] (· matches .invalidType _)
  ["def f() -> Span[Int, _]:", "    var ys: List[Int] = [1]", "    return ys[0:]"] (f := "f")
#guard rejects ["f(xs)"] (· matches .immutablePlace _)
  ["def f(s: Span[mut=False, Int, _]):", "    s[0] = 1"] (f := "f")
#guard rejects ["f(xs)"] (· matches .typeMismatch ..)
  ["def g(s: Span[mut=True, Int, _]):", "    s[0] = 1",
   "def f(xs: List[Int]):", "    g(xs[0:])"] (f := "f")
#guard rejects ["f(xs)"] (· matches .arityMismatch ..)
  ["def f(s: Span[Int]):", "    pass"] (f := "f")

-- A view of a view only reads.
#guard prints ["var a = Span(xs)", "a[0] = 4", "print(xs, List(a), Span(a))"]
  ["[4, 2, 3] [4, 2, 3] [4, 2, 3]"]
#guard rejects ["var a = Span(xs)", "var b = Span(a)", "b[0] = 4"] (· matches .immutablePlace _)

-- A view gives a generic function its elements' type.
#guard prints ["print(f(xs[1:]))"] ["2"]
  ["def f[E: Copyable](s: Span[E, _]) -> Int:", "    return len(s)"]

-- The origin in the type of a view is exact: a view of a list has that of the elements.
#guard prints ["var l = List[Span[Int, origin_of(xs[0])]]()", "print(len(l))"] ["0"]
#guard rejects ["var a: Span[Int, origin_of(xs)] = xs[1:]"] (· matches .typeMismatch ..)

-- A view into a value that no variable holds only reads, and the value lives as long as the view.
private def holder : List String :=
  ["struct K(Movable):", "    var l: List[Int]", "    def __init__(out self):", "        self.l = [1, 2]",
   "    def v(ref self) -> Span[Int, origin_of(self.l[0])]:", "        return self.l[:]",
   "    def __deinit__(deinit self):", "        print(\"end\")"]
#guard prints ["var a = K().v()", "print(xs[0])", "print(a)"] ["1", "[1, 2]", "end"] holder
#guard rejects ["var a = K().v()", "a[0] = 3"] (· matches .immutablePlace _) holder

#guard roundTrip ["f(xs)", "var a: Span[mut=False, Int, _] = xs[0:]"]
  ["def f(s: Span[Int, _], t: Span[mut=True, Int, _]) -> Span[Int, s.origin]:", "    return s"]

-- The list lives until the last use of its last view.
private def elements : List String :=
  ["struct T(ImplicitlyCopyable):", "    var n: Int", "    def __init__(out self, n: Int):",
   "        self.n = n", "    def __init__(out self, *, copy: Self):",
   "        print(\"copy\", copy.n)", "        self.n = copy.n + 100",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)"]

private def build : List String := ["var ys: List[T] = [T(1), T(2)]", "print(\"s\")"]

#guard prints (build ++ ["var a = ys[1:]", "print(\"t\")", "print(a[0].n)", "print(\"e\")"])
  ["s", "t", "2", "del 1", "del 2", "e"] elements
#guard prints (build ++ ["var a = ys[0:]", "var b = a[1:]", "print(\"t\")", "print(len(b))",
  "print(\"e\")"]) ["s", "t", "del 1", "del 2", "1", "e"] elements
#guard prints (build ++ ["var a = List(ys[1:])", "print(\"t\")", "print(a[0].n)"])
  ["s", "copy 2", "del 1", "del 2", "t", "102", "del 102"] elements

end MojoGrimoireTest.Parse.Views
