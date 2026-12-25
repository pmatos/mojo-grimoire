import MojoGrimoire.Parse.Subset
import MojoGrimoire.Print.Source
import MojoGrimoire.Interp.Run

/-!
Tests of the slices of a `List` (#1225). A strided slice gives a new list, and
an assignment to any slice is rejected. The slices of other values that the
compiler accepts or reports with no class are outside the subset. Each verdict is the pinned compiler's for
the program.
-/

namespace MojoGrimoireTest.Parse.Slices

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp
  MojoGrimoire.Print

private def source (body : List String) (before : List String := []) : String :=
  "\n".intercalate (before ++ ["def main():", "    var xs: List[Int] = [1, 2, 3]"] ++
    body.map ("    " ++ ·)) ++ "\n"

/-- Parses and runs the program, as the driver does; a syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (body : List String) (before : List String := []) : Option Outcome :=
  match parseSubset (source body before) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body out : List String) (before : List String := []) : Bool :=
  outcome body before == some (.finished out)

private def rejects (body : List String) (e : CheckError) (before : List String := []) : Bool :=
  outcome body before == some (.rejected ⟨"main", e⟩)

private def outside (body : List String) (before : List String := []) : Bool :=
  (outcome body before).isNone

/-- Whether the program reads back the same from what it is printed as. -/
private def roundTrip (body : List String) : Bool :=
  match parseRaw (source body) with
  | .ok prog => prog.roundTrips
  | .error _ => false

-- Which parts are written, in the eight forms, and that a literal `None`
-- is no part.
#guard roundTrip ["print(xs[:], xs[0:], xs[:2], xs[0:2])"]
#guard roundTrip ["print(xs[::1], xs[0::1], xs[:2:1], xs[0:2:1])"]
#guard roundTrip ["print(xs[::], xs[0:2:], xs[0:2:None], xs[None:None:2])", "xs[1:] += [1]",
  "xs[::2] = [1]"]

-- `Slice.indices`: negative bounds count from the end and are clamped, and a
-- step of 0 takes nothing.
#guard prints ["print(xs[::2], xs[::-1], xs[5:0:-1], xs[-2::1], xs[0:10:2])"]
  ["[1, 3] [3, 2, 1] [3, 2] [2, 3] [1, 3]"]
#guard prints ["print(xs[-10::-1], xs[2:0:1], xs[10::-1], xs[1:-1:1], xs[:0:-1])"]
  ["[] [] [3, 2, 1] [2] [3, 2]"]
#guard prints ["print(xs[-1::-1], xs[:-10:-1], xs[None:None:2], xs[0:3:0], xs[::0])"]
  ["[3, 2, 1] [3, 2, 1] [1, 3] [] []"]
#guard prints ["print(xs[0:3:9223372036854775807], xs[::-9223372036854775807])"] ["[1] [3]"]
#guard prints ["var k = -9223372036854775807 - 1", "print(xs[::k])"] ["[3]"]
#guard prints ["print(xs[::1 + 1], xs[-1 * 2::1], xs[::[1]], xs[[1] + 0::1])"]
  ["[1, 3] [2, 3] [1, 2, 3] [2, 3]"]

-- A value of type `None` is an omitted part; the list is measured once the
-- parts are evaluated.
#guard prints ["print(xs[nothing():2:1])"] ["n", "[1, 2]"]
  ["def nothing():", "    print(\"n\")"]
#guard prints ["print(xs[0:xs.pop():1])", "print(xs)"] ["[1, 2]", "[1, 2]"]

-- The result is a list of its own, at every depth.
#guard prints ["var a = xs[0:3:2]", "a[1] = 4", "xs.append(5)", "print(xs, a)"]
  ["[1, 2, 3, 5] [1, 4]"]
#guard prints ["var ys: List[List[Int]] = [[1], [2]]", "var a = ys[::-1]", "a[0][0] = 9",
  "print(ys, a)"] ["[[1], [2]] [[9], [1]]"]
#guard prints ["var a: List[Int] = xs[::1]", "a = a[::-1]", "xs = xs[1::1]",
  "print(a, xs, xs[::1] == xs, len(xs[::2]))"] ["[3, 2, 1] [2, 3] True 1"]

-- No getter takes a part that is neither an `Int` nor `None`, and a strided
-- one needs elements that can be copied.
#guard rejects ["print(xs[True::1])"] (.noMatchingMethod "__getitem__")
#guard rejects ["print(xs[::True])"] (.noMatchingMethod "__getitem__")
#guard rejects ["print(xs[True:2])"] (.noMatchingMethod "__getitem__")
#guard rejects ["var k: List[Int] = [1]", "print(xs[k::1])"] (.noMatchingMethod "__getitem__")
#guard rejects ["var ms = List[M]()", "var a = ms[0:1:1]"] (.noMatchingMethod "__getitem__")
  ["struct M(Movable):", "    var n: Int"]
#guard rejects ["var ms = List[M]()", "ms[::1] = ms"] (.noMatchingMethod "__getitem__")
  ["struct M(Movable):", "    var n: Int"]

-- A list literal initializes no bound, `Optional[Int]`, but converts to a
-- step, an `Int`.
#guard rejects ["print(xs[[1]:])"] (.noMatchingInit .int)
#guard rejects ["print(xs[:[1]])"] (.noMatchingInit .int)
#guard rejects ["print(xs[[1, 2]::1])"] (.noMatchingInit .int)
#guard rejects ["var k: Int", "print(xs[[k]:])"] (.noMatchingInit .int)
#guard rejects ["var k = 1", "print(xs[[k]::1])"] (.noMatchingInit .int)
#guard rejects ["xs[[1]:] = [1]"] (.noMatchingInit .int)
#guard rejects ["print(xs[[True]:])"] (.noMatchingMethod "__getitem__")
#guard rejects ["print(xs[[]:])"] (.noMatchingMethod "__getitem__")
#guard rejects ["print(xs[True:[1]])"] (.noMatchingMethod "__getitem__")
#guard rejects ["print(xs[List[Int]():])"] (.noMatchingMethod "__getitem__")

-- The other errors of reading a slice.
#guard rejects ["print(zz[::1])"] (.unknownVariable "zz")
#guard rejects ["print(xs[q::1])"] (.unknownVariable "q")
#guard rejects ["var ys: List[Int]", "print(ys[::1])"] (.uninitializedUse (.var "ys"))
#guard rejects ["var b = True", "print(b[0:1])"] (.notAList .bool)
#guard rejects ["var m = M()", "print(m[0:1])"] (.notAList (.struct "M"))
  ["struct M:", "    def __init__(out self):", "        pass"]
#guard rejects ["var a = [1, 2, 3]", "print(a[0:2:1])"] (.noMatchingMethod "__getitem__")
#guard rejects ["f(xs[::1])"] (.immutablePlace (.var "f"))
  ["def f(mut a: List[Int]):", "    pass"]

-- An assignment to a slice is rejected before its value is looked at.
#guard rejects ["xs[0:2] = [9]"] (.immutablePlace (.var "xs"))
#guard rejects ["xs[0:2:1] = q"] (.immutablePlace (.var "xs"))
#guard rejects ["xs[::2] += [1]"] (.immutablePlace (.var "xs"))
#guard rejects ["xs[0:2] += 1"] (.immutablePlace (.var "xs"))
#guard rejects ["xs[q:2] = [1]"] (.unknownVariable "q")
#guard rejects ["xs[True:] = 1"] (.noMatchingMethod "__getitem__")
#guard rejects ["xs[::True] = 1"] (.noMatchingMethod "__getitem__")

-- A contiguous slice gives a view (`MojoGrimoireTest.Parse.Views`), also
-- with a step that is omitted.
#guard prints ["print(xs[0:2:])", "print(xs[0:len(xs)])"] ["[1, 2]", "[1, 2, 3]"]
#guard prints ["print(xs[0:2:nothing()])"] ["[1, 2]"] ["def nothing():", "    pass"]

-- A number has no slices.
#guard rejects ["var k = 1", "print(k[0:1])"] (.typeMismatch .int .unknown)
#guard rejects ["var k = 1", "print(k[0:1:1])"] (.typeMismatch .int .unknown)
-- A member of a slice is a place in the temporary that holds it (#1599).
#guard prints ["print(xs[0:2:1][0])"] ["1"]
#guard prints ["print(xs[::1].__len__())"] ["3"]
#guard prints ["print(xs[::1]^)"] ["[1, 2, 3]"]
#guard prints ["print(mk()[::1])"] ["[1]"] ["def mk() -> List[Int]:", "    return [1]"]
-- A strided slice of a typed list is a value, held as a temporary
-- (#124, #1594).
#guard prints ["ref a = xs[0:3:2]", "a.append(9)", "print(len(a), len(xs))"] ["3 3"]
-- A list has no subscript with a slice among several indices (#1600).
#guard rejects ["print(xs[0:2, 1])"] (.noMatchingMethod "__getitem__")
#guard outside ["print(xs[1:2:3:4])"]
#guard outside ["print(xs.unsafe_take_allocation(1))"]

-- The list's last use is the slice, so its elements are destroyed before the
-- copies are used; a discarded slice is destroyed where it stands.
private def elements : List String :=
  ["struct T(Copyable):", "    var n: Int", "    def __init__(out self, n: Int):",
   "        self.n = n", "    def __deinit__(deinit self):", "        print(\"del\", self.n)"]

private def build : List String :=
  ["var ys = List[T]()", "ys.append(T(1))", "ys.append(T(2))", "ys.append(T(3))",
   "print(\"s\")"]

#guard prints (build ++ ["var a = ys[0:3:2]", "print(\"t\")", "print(a[0].n)", "print(\"e\")"])
  ["s", "del 1", "del 2", "del 3", "t", "1", "del 1", "del 3", "e"] elements
#guard prints (build ++ ["_ = ys[::-1]", "print(\"e\")"])
  ["s", "del 1", "del 2", "del 3", "del 3", "del 2", "del 1", "e"] elements
#guard prints (build ++ ["print(len(ys[0:2:1]))", "print(\"e\")"])
  ["s", "del 1", "del 2", "del 3", "del 1", "del 2", "2", "e"] elements
#guard prints (build ++ ["var a = ys[2:0:1]", "print(\"t\")", "print(len(a))", "print(\"e\")"])
  ["s", "del 1", "del 2", "del 3", "t", "0", "e"] elements

end MojoGrimoireTest.Parse.Slices
