import MojoGrimoire.Elab.Source
import MojoGrimoire.Parse.Subset

/-!
The shared source grammar accepts ordinary parsed forms and rejects
ownership annotations even when nested in a place or an inactive declaration.
-/

namespace MojoGrimoireTest.Elab.Source

open MojoGrimoire.Core MojoGrimoire.Elab MojoGrimoire.Parse

private def parsedSource (lines : List String) : Bool :=
  match parseSubset ("\n".intercalate lines) with
  | .error _ => false
  | .ok p => (SourceProgram.ofCore? p).isSome

-- The operator '%' and the literal "%" remain ordinary source, as do an
-- augmented assignment inside a loop.
#guard parsedSource ["def main():", "    var i = 3 % 2", "    while i < 2:",
  "        i += 1", "    print(i, \"%\")"]

-- A type error is still a source program.
#guard parsedSource ["def main():", "    var x: Missing = 1"]

private def readAt (e : Expr) : Expr := .place (.index (.var "xs") e)

#guard (readAt (.int 0)).sourceSyntax
#guard !(readAt (.temp "%0" (.int 0))).sourceSyntax
#guard !(readAt (.withDrops (.int 0) [] [] [])).sourceSyntax
#guard !(sourceBlock [.whileLoop (.bool true) [.ifElse (.bool true) []
  [.decl "%0" .int none]]])
#guard !(sourceBlock [.ifElse (.bool true) [.drop (.var "x")] []])
#guard !(sourceBlock [.whileLoop (.bool true) [.dropIfPresent (.var "x")]])

-- A source expression can contain a transferred receiver and a computed
-- index. Declaration ordering has a separate checker policy.
#guard (Expr.copy (.field (.transferred (.index (.var "xs") (.int 0))) "value")).sourceSyntax
private def staleOrder : Program :=
  { structs := [], funs := [⟨"main", [], .noneType, [], none⟩], order := [.func 9] }
#guard (SourceProgram.ofCore? staleOrder).isSome

private def earlier : FunDecl := ⟨"__init__", [], .noneType, [.drop (.var "x")], none⟩
private def retainingEarlier : StructDecl := ⟨"S", [], .none, false, none, none, [], [earlier]⟩
#guard !retainingEarlier.sourceSyntax

end MojoGrimoireTest.Elab.Source
