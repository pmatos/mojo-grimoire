import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of where an operator method declared with another number of operands
than its operator is rejected (#231): where a body first looks it up, by an
operator or a call by name, or else once the bodies are checked. Each
verdict is the pinned compiler's, probed on the nightly
1.3.0.dev2026111905.
-/

namespace MojoGrimoireTest.Parse.OperatorArity

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`; a syntax error gives
`none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parse ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- A struct `U` with a field `m` and the methods `ms`, each given by its
lines, a struct `V` with the methods `vs`, then `main`, whose body is
`body`, after `var u = U(1)` and `var v = V(1)`. -/
private def withU (ms vs : List (List String)) (body : List String) : List String :=
  ["@fieldwise_init", "struct U(Copyable):", "    var m: Int"] ++
    ms.flatMap (·.map ("    " ++ ·)) ++
    ["@fieldwise_init", "struct V(Copyable):", "    var k: Int"] ++
    vs.flatMap (·.map ("    " ++ ·)) ++
    ["def main():", "    var u = U(1)", "    var v = V(1)"] ++ body.map ("    " ++ ·)

private def rejectsIn (w : Name) (ms vs : List (List String)) (body : List String)
    (e : CheckError) : Bool :=
  runLines (withU ms vs body) == some (.rejected ⟨w, e⟩)

/-- Whether the program is rejected in `main` with a wrong number of
operands or arguments: an operator's call of a method of the wrong count
is that call's misfit, of its arguments to the parameters. -/
private def arityInMain (ms vs : List (List String)) (body : List String) : Bool :=
  runLines (withU ms vs body) matches some (.rejected ⟨"main", .arityMismatch ..⟩)

/-- The method `name` with the parameters `ps` after `self`, the result
`r` and the one line `ret` of its body. -/
private def m (name ps r ret : String) : List String :=
  [s!"def {name}(self{ps}) -> {r}:", s!"    return {ret}"]

private def radd1 : List String := m "__radd__" "" "Int" "200"

-- The reflected method is looked up when the forward one is missing or
-- does not fit: its operand count is the error there.
#guard arityInMain [radd1] [] ["print(1 + u)", "print(zz)"]
#guard arityInMain [] [m "__rsub__" "" "Int" "1"] ["print(u - v)", "print(zz)"]
#guard arityInMain [m "__add__" ", o: Int" "Int" "1", radd1] [] ["print(u + u)"]
#guard arityInMain [m "__gt__" "" "Bool" "True"] [] ["print(1 < u)"]
-- The forward method is looked up first, even when the reflected one fits.
#guard arityInMain [m "__add__" "" "Int" "1"] [m "__radd__" ", o: U" "Int" "2"]
  ["print(u + v)", "print(zz)"]
-- A forward method that fits leaves the reflected one unresolved, and so
-- does a use of another method: the error comes after the bodies.
#guard rejectsIn "main" [m "__add__" ", o: V" "Int" "1"] [m "__radd__" "" "Int" "2"]
  ["print(u + v)", "print(zz)"] (.unknownVariable "zz")
#guard rejectsIn "U.__radd__" [radd1] [] ["print(u.m)"] (.arityMismatch "__radd__" 2 1)
#guard rejectsIn "main" [radd1] [] ["print(zz)", "print(1 + u)"] (.unknownVariable "zz")
-- The operands are typed before the method is looked up.
#guard rejectsIn "main" [radd1] [] ["print(-zz + u)"] (.unknownVariable "zz")
-- A call by name resolves the method before its arguments are typed.
#guard rejectsIn "main" [radd1] [] ["print(u.__radd__())"] (.arityMismatch "__radd__" 2 1)
#guard rejectsIn "main" [m "__lt__" "" "Bool" "True"] [] ["print(u.__lt__(zz))"]
  (.arityMismatch "__lt__" 2 1)

end MojoGrimoireTest.Parse.OperatorArity
