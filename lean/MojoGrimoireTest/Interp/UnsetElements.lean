import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of elements of a list that hold no value (#1226): how they get one, and which uses
before that are not defined. Each output is the pinned compiler's.
-/

namespace MojoGrimoireTest.Interp.UnsetElements

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def node : List String :=
  ["@fieldwise_init", "struct Node(Copyable):", "    var a: Int", "    var b: Array[UInt8, 2]"]

/-- What the program with the statements `body` in `main` does. A syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate (node ++ ["def main():"] ++ body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body out : List String) : Bool := outcome body == some (.finished out)

/-- Whether the run reaches something that has no meaning. -/
private def undefined (body : List String) : Bool := outcome body matches some (.outside ..)

-- The list counts them, and an assignment gives each its value.
#guard prints ["var xs = List[Int](unsafe_uninit_length=3)", "for i in range(3):", "    xs[i] = i * i",
  "print(xs, len(xs), xs.capacity())"] ["[0, 1, 4] 3 3"]
-- `resize` keeps the elements before the new length.
#guard prints ["var xs: List[Int] = [1, 2, 3]", "xs.resize(unsafe_uninit_length=2)", "print(xs)",
  "xs.resize(unsafe_uninit_length=4)", "xs[2] = 5", "ref r = xs[3]", "r = 6", "print(xs)"]
  ["[1, 2]", "[1, 2, 5, 6]"]
-- Each part of an element gets its value on its own, and the list moves with those that have none.
#guard prints ["var xs = List[Node](unsafe_uninit_length=2)", "xs[1].b[0] = 7", "var ys = xs^",
  "ys[1].a = 4", "print(ys[1].a, ys[1].b[0], len(ys))"] ["4 7 2"]
-- One with a destructor gets its first value by a pointer.
#guard prints ["var xs = List[String](unsafe_uninit_length=1)", "xs.unsafe_ptr().unsafe_write(\"a\")",
  "print(xs)"] ["[a]"]

-- A copy of the list has none either, and reading one or ending a value that is not there is
-- not defined.
#guard prints ["var xs = List[Int](unsafe_uninit_length=1)", "var ys = xs.copy()", "ys[0] = 3", "print(ys)"] ["[3]"]
#guard undefined ["var xs = List[Int](unsafe_uninit_length=1)", "print(xs[0])"]
#guard undefined ["var xs = List[Int](unsafe_uninit_length=1)", "var ys = xs.copy()", "print(ys[0])"]
#guard undefined ["var xs = List[String](unsafe_uninit_length=1)", "xs[0] = \"a\"", "print(xs)"]

end MojoGrimoireTest.Interp.UnsetElements
