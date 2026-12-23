import MojoGrimoireProofs.Soundness.ListFragmentV2
import MojoGrimoireProofs.Soundness.StructFunctionsV1
import MojoGrimoire.Parse.Infer

/-!
The soundness fragments as decision procedures, for
`scripts/fragment_counts.lean`, which counts the conformance programs that
each covers, and for the tests that a program is in a fragment or not
(`docs/decisions/lean-model-trust.md#widening-a-fragment`). Each entry of
`registry` decides its fragment through a `Decidable` instance, so what it
reports is what the fragment says. A new fragment, and each version
`F.vN` of a widening, joins `registry` in the PR that defines it.

The syntax trees compare by `Place.beq`, `Expr.beq` and `Stmt.beq`, which
`Place.beq_iff`, `Expr.beq_iff` and `stmtBeq_iff` show to be equality;
the declarations of a program derive their equality from those.
-/

namespace MojoGrimoireTest.Soundness.Fragments

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse
open MojoGrimoire.Soundness
deriving instance DecidableEq for Program

/-- `ScalarMain` with its one function found among the program's. -/
theorem scalarMain_iff (prog : Program) : ScalarMain prog ↔ prog.structs = [] ∧
    ∃ fd ∈ prog.funs, prog.funs = [⟨"main", [], .noneType, fd.body, none⟩] ∧
      scalarBlock fd.body = true := by
  constructor
  · rintro ⟨structs, body, funs, block⟩
    exact ⟨structs, ⟨"main", [], .noneType, body, none⟩, by simp [funs], funs, block⟩
  · rintro ⟨structs, fd, -, funs, block⟩
    exact ⟨structs, fd.body, funs, block⟩

instance : DecidablePred ScalarMain := fun prog => decidable_of_iff _ (scalarMain_iff prog).symm

/-- Each soundness fragment, by its name, with a test of whether a program
is in it. -/
def registry : List (String × (Program → Bool)) :=
  [("ScalarMain", fun p => decide (ScalarMain p)),
   ("ScalarFunctions", fun p => decide (ScalarFunctions p)),
   ("ListFunctions", fun p => decide (ListFunctions p)),
   ("ListFunctions.v1", fun p => decide (ListFunctions.v1 p)),
   ("ListFunctions.v2", fun p => decide (ListFunctions.v2 p)),
   ("StructFunctions", fun p => decide (StructFunctions p)),
   ("StructFunctions.fieldwise", fun p => decide (StructFunctions.fieldwise p)),
   ("StructFunctions.v1", fun p => decide (StructFunctions.v1 p))]

/-- Whether the source parses to a program in the fragment of the given
name. -/
def inFragment (name source : String) : Bool :=
  match parse source, registry.lookup name with
  | .ok p, some test => test p
  | _, _ => false

#guard (registry.map (·.1)).eraseDups.length == registry.length

#guard inFragment "ScalarMain" "def main():\n    var x: Int = 1\n    print(x + 1)\n"
#guard !inFragment "ScalarMain" "def f() -> Int:\n    return 1\n\n\ndef main():\n    print(f())\n"
#guard inFragment "ScalarFunctions" "def f() -> Int:\n    return 1\n\n\ndef main():\n    print(f())\n"
#guard !inFragment "ScalarFunctions" "def main():\n    var xs: List[Int] = [1, 2]\n    print(len(xs))\n"
#guard inFragment "ListFunctions" "def main():\n    var xs: List[Int] = [1, 2]\n    print(len(xs))\n"
#guard inFragment "ListFunctions" "def main():\n    var xs: List[Int] = [1, 2]\n    print(xs[0])\n"
#guard !inFragment "ListFunctions" "def main():\n    var xs: List[Int] = [1, 2]\n    print(xs)\n"
#guard inFragment "ListFunctions.v2" "def main():\n    var xs: List[Int] = [1, 2]\n    print(xs[0])\n"
#guard !inFragment "ListFunctions.v2" "def main():\n    var xs: List[Int] = [1, 2]\n    print(xs)\n"

#guard inFragment "StructFunctions.fieldwise" readField
#guard inFragment "StructFunctions" readField
#guard inFragment "StructFunctions.v1" readField
#guard !inFragment "ListFunctions" readField

end MojoGrimoireTest.Soundness.Fragments
