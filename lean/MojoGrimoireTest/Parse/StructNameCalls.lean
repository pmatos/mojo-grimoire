import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of a call of a method through its struct's name, `M.get(m)` (#387):
the compiler reads it as a call of the method with the receiver as its
first argument, passed by the method's `self` convention. Inference makes
it the call `M.get` (`MojoGrimoire.Core.methodCallee`) when the name is no
variable in scope and its struct declares the method, so that validation
and execution treat the receiver as any other argument. Each verdict is
the pinned compiler's for the program, probed on the nightly
1.3.0.dev2026111905.
-/

namespace MojoGrimoireTest.Parse.StructNameCalls

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`, as the driver does; a
syntax error, or a construct outside the subset, gives `none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The construct outside the subset of the program whose lines are `ls`. -/
private def outsideOf (ls : List String) : Option Outside :=
  match parseSubset ("\n".intercalate ls) with
  | .error (.outside o) => some o
  | _ => none

/-- A struct `M` with the field `n` and the methods `ms`, each given by its
lines, then `main`, whose body is `body`. -/
private def withM (ms : List (List String)) (body : List String) : List String :=
  ["@fieldwise_init", "struct M(Movable):", "    var n: Int"] ++
    ms.flatMap (·.map ("    " ++ ·)) ++ ["def main():"] ++ body.map ("    " ++ ·)

/-- The method `name` of `M`, whose `self` takes the convention `conv` and
whose further parameters are `ps`, with the result `r` and the one line
`ret` of its body. -/
private def m (name conv ps r ret : String) : List String :=
  [s!"def {name}({conv}self{ps}) -> {r}:", s!"    return {ret}"]

/-- The method `name` of `M`, whose `self` takes the convention `conv` and
whose further parameters are `ps`, with the body `body`. -/
private def mb (name conv ps : String) (body : List String) : List String :=
  [s!"def {name}({conv}self{ps}):"] ++ body.map ("        " ++ ·)

private def prints (ms : List (List String)) (body out : List String) : Bool :=
  runLines (withM ms body) == some (.finished out)

private def rejects (ms : List (List String)) (body : List String) (e : CheckError) : Bool :=
  runLines (withM ms body) == some (.rejected ⟨"main", e⟩)

-- Inference makes the call of the method, the receiver first.
#guard (parse "@fieldwise_init\nstruct M(Movable):\n    var n: Int\n    def get(self) -> Int:\n        return self.n\ndef main():\n    var m = M(7)\n    print(M.get(m))").toOption.map
    (fun p => (p.funs.head?.map (·.body)) == some [.decl "m" (.struct "M") (some (.call "M" [.int 7])),
      .print [.call "M.get" [.place (.var "m")]]]) == some true

-- The receiver is passed by the method's `self` convention, and a call
-- through the struct's name leaves its receiver usable.
#guard prints [m "get" "" "" "Int" "self.n"] ["var m = M(7)", "print(M.get(m))",
  "print(M.get(m))"] ["7", "7"]
#guard prints [m "get" "imm " "" "Int" "self.n"] ["var m = M(7)", "print(M.get(m))"] ["7"]
#guard prints [m "get" "ref " "" "Int" "self.n"] ["var m = M(7)", "print(M.get(m))"] ["7"]
#guard prints [mb "bump" "mut " "" ["self.n += 1"]] ["var m = M(7)", "M.bump(m)",
  "M.bump(m)", "print(m.n)"] ["9"]
#guard prints [m "take" "var " "" "Int" "self.n + 1"] ["var m = M(7)", "print(M.take(m^))"]
  ["8"]
-- A method with another parameter takes it after the receiver, and a
-- temporary receiver is destroyed after the call.
#guard prints [m "add" "" ", k: Int" "Int" "self.n + k"] ["var m = M(7)", "print(M.add(m, 3))"]
  ["10"]
#guard prints [m "get" "" "" "Int" "self.n"] ["print(M.get(M(7)))"] ["7"]

-- The receiver's misfit is the call's, as the compiler reports it.
#guard rejects [m "get" "" "" "Int" "self.n"] ["print(M.get(True))"]
  (.typeMismatch (.struct "M") .bool)
#guard rejects [m "get" "" "" "Int" "self.n"] ["var m = M(7)", "print(M.get(m, 1))"]
  (.arityMismatch "M.get" 1 2)
#guard rejects [m "get" "mut " "" "Int" "self.n"] ["M.get(M(7))"]
  (.immutablePlace (.var "M.get"))
-- A `var self` method moves its receiver: a place needs its transfer.
#guard rejects [m "get" "var " "" "Int" "self.n"] ["var m = M(7)", "print(M.get(m))"]
  (.implicitCopy (.struct "M"))
-- A method that the struct does not declare is an attribute its name lacks.
#guard rejects [m "get" "" "" "Int" "self.n"] ["var m = M(7)", "print(M.nope(m))"]
  (.unknownAttribute "M" "nope")
-- Inside the struct's own methods, `Self` is its name.
#guard prints [m "get" "" "" "Int" "self.n", m "via" "" "" "Int" "Self.get(self)"]
  ["var m = M(7)", "print(m.via())"] ["7"]
-- A variable of that name hides the struct, whose type then has no method.
#guard rejects [m "get" "" "" "Int" "self.n"] ["var M = 1", "print(M.get(M))"]
  (.unknownAttribute "Int" "get")
-- An overloaded method called through its struct runs the declaration
-- that fits its arguments, and one that none fits is no matching function
-- (#417), as the pin prints and rejects them.
#guard prints [m "get" "" "" "Int" "self.n", m "get" "" ", g: Bool" "Int" "0"]
  ["var m = M(7)", "print(M.get(m), M.get(m, True), m.get(), m.get(False))"] ["7 0 7 0"]
#guard rejects [m "get" "" "" "Int" "self.n", m "get" "" ", g: Bool" "Int" "0"]
  ["var m = M(7)", "print(M.get(m, 1))"] (.noMatchingInit .unknown)

end MojoGrimoireTest.Parse.StructNameCalls
