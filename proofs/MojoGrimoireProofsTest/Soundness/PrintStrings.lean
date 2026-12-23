import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarFunctions
import MojoGrimoireProofsTest.Soundness.Fragments

/-! A print statement can interleave string literals and scalar arguments.
A literal writes its text directly. A variable is read after the last
argument has run, even across a literal. -/

namespace MojoGrimoireTest.Soundness.PrintStrings

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse
open MojoGrimoire.Soundness

private def covered (p : Program) : Bool :=
  decide (OpFunctions p) && p.structs.all StructDecl.sourceSyntax && p.funs.all FunDecl.sourceSyntax &&
    (checkProgram p matches .ok ()) && stripProgram (elabProgram p) == p

private def mixed : String :=
  "def main():\n    print(\"a\", 1)\n    print(\"b\")\n    print(True, \"c\")\n"

#guard (parse mixed).toOption.any fun p =>
  covered p && MojoGrimoire.Interp.run p 1000 == .finished ["a 1", "b", "True c"]

private def delayed : String :=
  "def change(mut x: Int) -> Int:\n    x = 7\n    print(\"changed\")\n    return 3\n\n" ++
  "def main():\n    var x: Int = 1\n    var xs: List[Int] = [4]\n" ++
  "    print(x, \"then\", change(x), \"last\", xs[0])\n"

#guard (parse delayed).toOption.any fun p =>
  covered p && MojoGrimoire.Interp.run p 1000 == .finished ["changed", "7 then 3 last 4"]

private def uninitialized : String :=
  "def main():\n    var x: Int\n    print(\"x\", x)\n"

#guard (parse uninitialized).toOption.any fun p =>
  decide (OpFunctions p) && (checkProgram p matches .error ⟨_, .uninitializedUse _⟩)

-- The literal is a whole argument of a print statement only.
#guard (parse mixed).toOption.any fun p =>
  !opExpr p [] (.str "a") && !opArg p [] (.str "a") &&
    !opStmt p [] [] [] (.print [.unary .neg (.str "a")])

end MojoGrimoireTest.Soundness.PrintStrings
