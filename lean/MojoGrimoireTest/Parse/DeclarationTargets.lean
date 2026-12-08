import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of an assignment without `var` whose target is a declaration rather
than a variable (#431). A struct or a function of the program, or a name of
the standard library's prelude that no struct or function of the program
hides, is `immutablePlace` when no variable in scope has its name, before
its value. So is a subscript of a function or of a prelude name, once each
index expression's own error is reported and before the index's misfit or
the value. Each verdict is the pinned compiler's, probed on the nightly
1.3.0.dev2026111905.
-/

namespace MojoGrimoireTest.Parse.DeclarationTargets

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`, as the driver does; a
syntax error, or a construct outside the subset, gives `none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def mainOf (body : List String) : List String :=
  ["def main():"] ++ body.map ("    " ++ ·)

private def rejectsIn (ls : List String) (e : CheckError) (fn : String := "main") : Bool :=
  runLines ls == some (.rejected ⟨fn, e⟩)

private def rejects (body : List String) (e : CheckError) : Bool :=
  rejectsIn (mainOf body) e

private def prints (ls out : List String) : Bool :=
  runLines ls == some (.finished out)

/-- A struct `P`, on the first four lines. -/
private def structP : List String :=
  ["@fieldwise_init", "struct P(Movable):", "    var x: Int"]

/-- A struct `len`, which hides the prelude's function, on the first four
lines. -/
private def structLen : List String :=
  ["@fieldwise_init", "struct len(Movable):", "    var x: Int"]

/-- The function `f`, on the first two lines. -/
private def funF : List String :=
  ["def f() -> Int:", "    return 1"]

-- A struct of the program, whatever its name, and a function of it.
#guard rejectsIn (structP ++ mainOf ["P = 5", "print(1)"])
  (.immutablePlace (.var "P"))
#guard rejectsIn (structLen ++ mainOf ["len = 5", "print(1)"])
  (.immutablePlace (.var "len"))
#guard rejectsIn (structLen ++ mainOf ["len += 5", "print(1)"])
  (.immutablePlace (.var "len"))
#guard rejectsIn (funF ++ mainOf ["f = 5", "print(1)"])
  (.immutablePlace (.var "f"))
#guard rejectsIn (funF ++ mainOf ["f += 1", "print(1)"])
  (.immutablePlace (.var "f"))
#guard rejectsIn (["def len() -> Int:", "    return 1"] ++ mainOf ["len = 5"])
  (.immutablePlace (.var "len"))
#guard rejects ["main = 5", "print(1)"] (.immutablePlace (.var "main"))
-- Before the value's own errors, after an earlier statement's.
#guard rejectsIn (structP ++ mainOf ["P = zz"])
  (.immutablePlace (.var "P"))
#guard rejectsIn (funF ++ mainOf ["f = zz"])
  (.immutablePlace (.var "f"))
#guard rejects ["print(zz)", "len[0] = 5"] (.unknownVariable "zz")
-- A subscript of a function or of a prelude name.
#guard rejects ["len[0] = 5", "print(1)"]
  (.immutablePlace (.index (.var "len") (.int 0)))
#guard rejects ["len[0][0] = 5", "print(1)"]
  (.immutablePlace (.index (.index (.var "len") (.int 0)) (.int 0)))
#guard rejects ["len[True] = 5", "print(1)"]
  (.immutablePlace (.index (.var "len") (.bool true)))
-- An index expression's own error comes first; its misfit and the value,
-- after the immutability.
#guard rejects ["len[zz] = 5"] (.unknownVariable "zz")
#guard rejects ["len[0][zz] = 5"] (.unknownVariable "zz")
#guard rejects ["len[zz][0] = 5"] (.unknownVariable "zz")
#guard rejects ["len[0] = zz"]
  (.immutablePlace (.index (.var "len") (.int 0)))
-- A variable or a parameter of the name is assigned as any other.
#guard prints (mainOf ["var len = 5", "len = 6", "len += 1", "print(len)"]) ["7"]

end MojoGrimoireTest.Parse.DeclarationTargets
