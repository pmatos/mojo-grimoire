import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of `p.copy()` on a list or an array whose elements cannot be copied
(#428): Mojo finds `copy` and reports that its constraint on the element
type fails, `violatedConstraint`, where it reports a struct that cannot be
copied as one with no `copy`, `notCopyable`. Elements that can be copied,
explicitly or implicitly, let the copy go through, at any depth of lists
and arrays. A copy with an argument stays `arityMismatch` (#410). Each
verdict is the pinned compiler's for the program, probed on the nightly
1.3.0.dev2026111905.
-/

namespace MojoGrimoireTest.Parse.SequenceCopy

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`, as the driver does; a
syntax error, or a construct outside the subset, gives `none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- A struct `C` that can be copied, a struct `I` that is implicitly
copyable, and a struct `M` that cannot be copied, then `main`, whose body
is `body`. -/
private def program (body : List String) : List String :=
  ["@fieldwise_init", "struct C(Copyable):", "    var x: Int",
   "@fieldwise_init", "struct I(ImplicitlyCopyable):", "    var x: Int",
   "@fieldwise_init", "struct M(Movable):", "    var x: Int",
   "@fieldwise_init", "struct S(Movable):", "    var xs: List[M]",
   "def main():"] ++ body.map ("    " ++ ·)

private def rejects (body : List String) (e : CheckError) : Bool :=
  runLines (program body) == some (.rejected ⟨"main", e⟩)

private def prints (body out : List String) : Bool :=
  runLines (program body) == some (.finished out)

private def copyList : CheckError := .violatedConstraint (.list (.struct "M")) "copy"
private def copyArray : CheckError := .violatedConstraint (.array (.struct "M") 2) "copy"

-- An empty list, a list built from a literal, and one grown with `append`:
-- the constraint on the element type fails whatever the elements.
#guard rejects ["var xs: List[M] = []", "var ys = xs.copy()", "print(len(ys))"] copyList
#guard rejects ["var xs: List[M] = [M(1), M(2)]", "var ys = xs.copy()", "print(len(ys))"] copyList
#guard rejects ["var xs: List[M] = []", "xs.append(M(1))", "var ys = xs.copy()",
    "print(len(ys))"] copyList
-- An array, of its inferred size, and one of size 0.
#guard rejects ["var xs = [M(1), M(2)]", "var ys = xs.copy()", "print(len(ys))"] copyArray
#guard rejects ["var xs: Array[M, 0] = []", "var ys = xs.copy()", "print(len(ys))"]
  (.violatedConstraint (.array (.struct "M") 0) "copy")

-- The rule holds at any depth of lists and arrays.
#guard rejects ["var xs: List[List[M]] = []", "var ys = xs.copy()", "print(len(ys))"]
  (.violatedConstraint (.list (.list (.struct "M"))) "copy")
#guard rejects ["var xs = [[M(1)]]", "var ys = xs.copy()", "print(len(ys))"]
  (.violatedConstraint (.array (.array (.struct "M") 1) 1) "copy")
#guard rejects ["var xs: List[Array[M, 1]] = []", "var ys = xs.copy()", "print(len(ys))"]
  (.violatedConstraint (.list (.array (.struct "M") 1)) "copy")
-- The receiver is the element of a list, and a field of a struct.
#guard rejects ["var xss: List[List[M]] = []", "var ys = xss[0].copy()", "print(len(ys))"] copyList
#guard rejects ["var s = S(List[M]())", "var ys = s.xs.copy()", "print(len(ys))"] copyList

-- The failure comes where the compiler resolves `copy`, before it reads
-- the receiver or an index, but after the place is typed.
#guard rejects ["var xs: List[M]", "var ys = xs.copy()", "print(len(ys))"] copyList
#guard rejects ["var xs: List[M] = []", "var zs = xs^", "var ys = xs.copy()",
    "print(len(ys))"] copyList
#guard rejects ["var k: Int", "var xss: List[List[M]] = []", "var ys = xss[k].copy()",
    "print(len(ys))"] copyList
#guard rejects ["var xss = [[M(1)]]", "var ys = xss[5].copy()", "print(len(ys))"]
  (.violatedConstraint (.array (.struct "M") 1) "copy")
#guard rejects ["var xss = [[M(1)]]", "var ys = xss[True].copy()", "print(len(ys))"]
  (.noMatchingMethod "__getitem__")

-- Elements that can be copied, explicitly or implicitly, at any depth.
#guard prints ["var xs: List[C] = []", "xs.append(C(1))", "var ys = xs.copy()",
    "print(len(ys))"] ["1"]
#guard prints ["var xs: List[I] = []", "xs.append(I(1))", "var ys = xs.copy()",
    "print(len(ys))"] ["1"]
#guard prints ["var xs: List[List[Int]] = []", "var ys = xs.copy()", "print(len(ys))"] ["0"]
#guard prints ["var xs = [C(1), C(2)]", "var ys = xs.copy()", "print(len(ys))"] ["2"]

-- A struct that cannot be copied still has no `copy`; an argument is still
-- a wrong number of them, whatever the elements (#410).
#guard rejects ["var m = M(1)", "var n = m.copy()", "print(n.x)"]
  (.notCopyable (.struct "M"))
#guard rejects ["var xs: List[M] = []", "var ys = xs.copy(1)", "print(len(ys))"]
  (.arityMismatch "copy" 0 1)
#guard rejects ["var xs = [M(1), M(2)]", "var ys = xs.copy(1)", "print(len(ys))"]
  (.arityMismatch "copy" 0 1)

end MojoGrimoireTest.Parse.SequenceCopy
