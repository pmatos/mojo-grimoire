import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of values of the type `Slice`, of the slices of structs, and of
bounds that are an `Optional[Int]` (#1225). Each verdict is the pinned
compiler's for the program.
-/

namespace MojoGrimoireTest.Parse.StructSlices

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program, as the driver does; a syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (before body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate (before ++ ["def main():",
    "    var xs: List[Int] = [1, 2, 3, 4]"] ++ body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body out : List String) (before : List String := []) : Bool :=
  outcome before body == some (.finished out)

/-- Whether `main` is rejected with an error that `e` accepts. -/
private def rejects (body : List String) (e : CheckError → Bool) (before : List String := []) : Bool :=
  match outcome before body with
  | some (.rejected r) => r.decl == "main" && e r.error
  | _ => false

-- A `Slice` is made from its bounds, with or without a step; `slice` makes one too.
#guard prints ["print(Slice(1, 2), Slice(1, 2, 3), Slice(None, None, -1))"]
  ["Slice(1, 2, None) Slice(1, 2, 3) Slice(None, None, -1)"]
#guard prints ["print(slice(3), slice(1, 2), slice(None, 2, None))"]
  ["Slice(None, 3, None) Slice(1, 2, None) Slice(None, 2, None)"]
#guard rejects ["print(Slice(3))"] (· matches .noMatchingInit _)
#guard rejects ["print(Slice(1, None))"] (· matches .noMatchingInit _)
#guard rejects ["print(Slice(True, 2))"] (· matches .noMatchingInit _)

-- It is a value with three parts, that is copied, compared and written.
#guard prints ["var s = Slice(1, 3)", "var t = s", "t.start = 0", "print(s, t, s == t, s != t)",
  "print(s.end.value(), Bool(s.step))"]
  ["Slice(1, 3, None) Slice(0, 3, None) False True", "3 False"]
#guard rejects ["var s = Slice(1, 2)", "print(s.nope)"] (· matches .unknownAttribute ..)
#guard rejects ["var s = Slice(1, 2)", "print(s < s)"] (· matches .missingMethod ..)

-- A list that is indexed by one gives a new list, never a view.
#guard prints ["var s = Slice(1, 3)", "var ys = xs[s]", "ys[0] = 9",
  "print(xs, ys, xs[Slice(None, None, -1)])"] ["[1, 2, 3, 4] [9, 3] [4, 3, 2, 1]"]
#guard rejects ["xs[Slice(0, 1)] = xs"] (· matches .immutablePlace _)
#guard rejects ["var v = xs[1:]", "print(v[Slice(0, 1)])"] (· matches .noMatchingMethod _)

-- A bound may be an `Optional[Int]`, omitted when it is empty; a step may not.
#guard prints ["var o = Optional[Int](1)", "var e = Optional[Int]()",
  "print(xs[o:])", "print(xs[:o])", "print(xs[o:e])", "print(xs[e:3:2])"]
  ["[2, 3, 4]", "[1]", "[2, 3, 4]", "[1, 3]"]
#guard rejects ["var o = Optional[Int](1)", "print(xs[::o])"] (· matches .noMatchingInit _)
#guard rejects ["var o = Optional[Int](1)", "print(xs[[1]::o])"] (· matches .noMatchingInit _)
#guard rejects ["var o = Optional[Int](1)", "print(xs[True::o])"] (· matches .noMatchingMethod _)
#guard rejects ["var o = Optional[Int](1)", "print(\"abc\"[o:])"] (· matches .ambiguousStringSlice)

-- No number but an `Int` is a start or an end, and one as the step is taken
-- for an index. An array has one getter that takes a slice, so a part that
-- does not fit is one that nothing initializes.
#guard rejects ["print(xs[1.5:])"] (· matches .noMatchingMethod _)
#guard rejects ["print(xs[UInt(1):])"] (· matches .noMatchingMethod _)
#guard rejects ["print(xs[1:2:1.5])"] (· matches .violatedConstraint ..)
#guard rejects ["var n: Array[Int, 2] = [1, 2]", "print(n[1.5:])"] (· matches .noMatchingInit _)
#guard rejects ["var n: Array[Int, 2] = [1, 2]", "print(n[\"a\"::1])"] (· matches .noMatchingInit _)
#guard rejects ["var n: Array[Int, 2] = [1, 2]", "print(n[1:2:1])"] (· matches .noMatchingMethod _)

private def struct_ (methods : List String) : List String :=
  ["struct A(Movable):", "    var a: Int", "    def __init__(out self, a: Int):",
   "        self.a = a", "    def __deinit__(deinit self):", "        print(\"del\", self.a)"] ++
  methods.map ("    " ++ ·) ++ ["def num(n: Int) -> Int:", "    print(\"num\", n)", "    return n"]

private def getter : List String :=
  ["def __getitem__(self, s: Slice) -> Int:", "    print(\"get\", s)", "    return self.a"]

private def setter : List String :=
  ["def __setitem__(mut self, s: Slice, v: Int):", "    print(\"set\", s, v)", "    self.a += v"]

-- A slice of a struct calls its getter with a `Slice` of the parts, once
-- they are read in order.
#guard prints ["var a = A(5)", "print(a[num(1):num(2)], a[:], a[::num(3)])"]
  ["num 1", "num 2", "get Slice(1, 2, None)", "get Slice(None, None, None)", "num 3",
   "get Slice(None, None, 3)", "del 5", "5 5 5"] (struct_ getter)
#guard prints ["var a = A(5)", "var s = Slice(1, 2)", "var o = Optional[Int](3)",
  "print(a[s], a[o:o:o])"]
  ["get Slice(1, 2, None)", "get Slice(3, 3, 3)", "del 5", "5 5"] (struct_ getter)
#guard rejects ["var a = A(5)", "a[1:2] = 3"] (· matches .immutablePlace _) (struct_ getter)
#guard rejects ["var a = A(5)", "print(a[1])"] (· matches .typeMismatch ..) (struct_ getter)
#guard rejects ["var a = A(5)", "print(a[[1]:])"] (· matches .noMatchingInit _) (struct_ getter)

-- A write calls its setter, an augmented one both.
#guard prints ["var a = A(5)", "a[1:2] = 3", "a[1:] += 1", "print(a.a)"]
  ["set Slice(1, 2, None) 3", "get Slice(1, None, None)", "set Slice(1, None, None) 9", "17", "del 17"]
  (struct_ (getter ++ setter))
#guard rejects ["var a = A(5)", "a[1:2] = 3"] (· matches .missingMethod ..) (struct_ setter)
#guard rejects ["var a = A(5)", "print(a[1:2])"] (· matches .missingMethod ..) (struct_ setter)
#guard rejects ["var a = A(5)", "a[1:2] = 3"] (· matches .notAList _) (struct_ [])

-- A struct may have a getter for an index beside it.
#guard prints ["var a = A(5)", "print(a[0], a[1:])"] ["get Slice(1, None, None)", "del 5", "0 5"]
  (struct_ (getter ++ ["def __getitem__(self, i: Int) -> Int:", "    return i"]))

-- The getters that take a slice are overloads like any other, and a part that is no
-- number fits none of them (#2047).
#guard prints ["var a = A(5)", "print(a[1:2], a[::num(3), 4])"] ["num 3", "del 5", "1 4"]
  (struct_ ["def __getitem__(self, s: Slice) -> Int:", "    return 1",
    "def __getitem__(self, s: Slice, i: Int) -> Int:", "    return i"])
#guard rejects ["var a = A(5)", "print(a[\"x\":])"] (· matches .typeMismatch ..) (struct_ getter)

private def pair : List String :=
  ["def __getitem__(self, i: Int, s: Slice) -> Int:", "    print(\"get\", i, s)", "    return 5",
   "def __setitem__(mut self, i: Int, s: Slice, v: Int):", "    print(\"set\", i, s, v)"]

-- A slice stands beside other indices, by its name too, and is read in its turn.
#guard prints ["var a = A(1)", "a[1, 2:3] = 4", "a[num(1), :] += 4", "print(a[s=num(2):num(3), i=0])"]
  ["set 1 Slice(2, 3, None) 4", "num 1", "get 1 Slice(None, None, None)", "set 1 Slice(None, None, None) 9",
   "num 2", "num 3", "get 0 Slice(2, 3, None)", "del 1", "5"] (struct_ pair)
#guard rejects ["print(xs[1:2, 3])"] (· matches .noMatchingMethod _)

-- `indices` gives the bounds for a length, the nearest ones inside it.
#guard prints ["print(slice(1, 20, 2).indices(10), Slice(None, None, -1).indices(5), slice(-3, None, 1).indices(2))"]
  ["(1, 10, 2) (4, -1, -1) (0, 2, 1)"]

private def kinds : List String :=
  "from std.builtin.builtin_slice import ContiguousSlice, StridedSlice" ::
    struct_ ["def __getitem__(self, s: ContiguousSlice) -> Int:", "    return s.indices(10)[0]",
      "def __getitem__(self, s: StridedSlice) -> String:", "    return String(s)"]

-- A written slice is of the kind that a getter takes: strided when it has a step.
#guard prints ["var a = A(1)", "print(a[-3:], a[1:None:None], a[::2])"] ["del 1", "7 1 Slice(None, None, 2)"] kinds
#guard rejects ["print(ContiguousSlice(1, 2, None) == ContiguousSlice(1, 2, None))"] (· matches .missingMethod ..) kinds
#guard rejects ["var s: ContiguousSlice = slice(1, 2)"] (· matches .typeMismatch ..) kinds

end MojoGrimoireTest.Parse.StructSlices
