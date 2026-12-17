import MojoGrimoire.Check.Expr

/-!
A core program may supply a variable named `None`. String construction
then reads its value, just like a return by reference (#835, #238).
-/

namespace MojoGrimoireTest.Check.StringConstruction

open MojoGrimoire.Core MojoGrimoire.Check

private def construct (vars : List VarState) : Except CheckError (Ty × State) :=
  let prog : Program := { structs := [], funs := [] }
  let call := Expr.call "String" [.place (.var "None")]
  (checkExprAs prog false call).run
    { vars, live := true, stale := [], changes := .empty, resolved := [] }

#guard construct [] matches .error (.noMatchingInit .string)
#guard construct [⟨"None", .int, .owned, [], [], [[]], [], []⟩] matches .ok (.string, _)

end MojoGrimoireTest.Check.StringConstruction
