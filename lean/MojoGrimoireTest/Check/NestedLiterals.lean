import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Deep nesting of literals and calls that hold an error (#335, #1006). Each
program is checked in time linear in its depth: one that types an element once
more at each level would not end here. Each verdict is the pinned compiler's
for the same program at depth 64 (`tests/conformance/order/*_deep.mojo`).
-/

namespace MojoGrimoireTest.Check.NestedLiterals

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of the program whose lines are `ls`; `none` when it is not
read. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- `x` between 30 of `left` and 30 of `right`. -/
private def nest (left x right : String) : String :=
  String.join (List.replicate 30 left) ++ x ++ String.join (List.replicate 30 right)

/-- Whether `main`, whose body is `body`, after the declarations `decls`, is
rejected with an error that `kind` accepts. -/
private def rejects (decls body : List String) (kind : CheckError → Bool) : Bool :=
  match runLines (decls ++ "def main():" :: body.map ("    " ++ ·)) with
  | some (.rejected ⟨"main", e⟩) => kind e
  | _ => false

/-- A type whose values are not implicitly copyable. -/
private def moved : List String :=
  ["struct M(Movable):", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n"]

-- Literals passed to a parameter: of a list, of an array, of a method and of `concat`.
#guard rejects ["def f(a: List[Int]) -> Int:", "    return 1"] ["print(" ++ nest "f([" "True" "])" ++ ")"]
  (· matches .typeMismatch ..)
#guard rejects ["def g(var x: Array[Int, 1]) -> Array[Int, 2]:", "    return [1, 2]"]
  ["var c = " ++ nest "g([" "0" "])"] (· matches .typeMismatch ..)
#guard rejects ["struct S(Movable):", "    var n: Int", "    def __init__(out self):", "        self.n = 1",
    "    def g(self, var x: Array[Int, 1]) -> Array[Int, 2]:", "        return [1, 2]"]
  ["var s = S()", "var c = " ++ nest "s.g([" "0" "])"] (· matches .typeMismatch ..)
#guard rejects [] ((List.range 30).map (fun i => s!"var a{i}: Array[Int, 1] = [{i}]") ++
    ["var c = " ++ String.join ((List.range 30).map (s!"a{·}^.concat([")) ++ "0" ++ String.join (List.replicate 30 "])")])
  (· matches .typeMismatch ..)
#guard rejects (moved ++ ["def k(var a: List[M]) -> M:", "    return M(1)"])
  ["var p = M(1)", "var q = " ++ nest "k([" "p" "])"] (· matches .implicitCopy _)

-- Literals with no type expected, and those passed to `len`.
#guard rejects [] ["var x = " ++ nest "[" "True" ", 1]"] (· matches .typeMismatch ..)
#guard rejects moved ["var p = M(1)", "var x = " ++ nest "[" "p" "]"] (· matches .implicitCopy _)
#guard rejects [] ["print(" ++ nest "len([" "1" ", True])" ++ ")"] (· matches .noMatchingInit ..)
#guard runLines ["def main():", "    print(" ++ nest "len([" "1" "])" ++ ")"] == some (.finished ["1"])

-- Literals in the index of a place, and as operands.
#guard rejects moved ["var l: List[Int] = [1]", "var p = M(1)", "print(" ++ nest "l[[" "p" ", True]]" ++ ")"]
  (· matches .noMatchingMethod ..)
#guard rejects ["def r(i: Int) raises -> Int:", "    return i"]
  ["var a: Array[Int, 1] = [0]", "print(" ++ nest "a[[True, " "r(1)" "]]" ++ ")"] (· matches .typeMismatch ..)
#guard rejects moved ["var p = M(1)", "print(" ++ nest "not [" "p" "]" ++ ")"] (· matches .implicitCopy _)

-- A call that returns a reference to a part of an element.
#guard rejects (moved ++ ["    def pick(ref self, var a: M) -> ref [self] M:", "        return self"])
  ["var l = List[M]()", "l.append(M(1))", "var p = M(1)", "var q = " ++ nest "l[0].pick(" "p" ")"]
  (· matches .implicitCopy _)

end MojoGrimoireTest.Check.NestedLiterals
