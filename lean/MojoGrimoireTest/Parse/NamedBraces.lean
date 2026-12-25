import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of braces with names, `{x=1}`, and of targets of a `for` that are
expressions (#1810). Each expected outcome is the compiler's (the pinned
nightly); `tests/sweep/named-braces/` records many more.
-/

namespace MojoGrimoireTest.Parse.NamedBraces

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The program of the structs `Pt` and `Ln`, the declarations `decls`, and a `main` whose body
is `body`. -/
private def program (body decls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate (["@fieldwise_init", "struct Pt(ImplicitlyCopyable):", "    var x: Int", "    var y: Int",
    "@fieldwise_init", "struct Ln(ImplicitlyCopyable):", "    var p: Pt", "    var n: Int"] ++ decls ++
    "def main():" :: body.map ("    " ++ ·)))

/-- What the program does when it is accepted. -/
private def runMain (body : List String) (decls : List String := []) : Option Outcome :=
  match program body decls with
  | .ok prog => if (checkProgram prog).isOk then some (run prog 100000) else none
  | .error _ => none

/-- The error that rejects the program. -/
private def rejection (body : List String) (decls : List String := []) : Option CheckError :=
  match program body decls with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error (.rejected r) => some r.error
  | .error _ => none

-- Braces with names are a call of the type that is expected.
#guard runMain ["var p: Pt = {y=1, x=2}", "p = {3, y=p.x}", "print(p.x, p.y)"] == some (.finished ["3 2"])
#guard runMain ["var l: Ln = {p={x=1, y=2}, n=3}", "print(l.p.y, l.n)"] == some (.finished ["2 3"])
#guard rejection ["var p: Pt = {x=1}"] matches some (.noMatchingInit _)
#guard rejection ["var p: Pt = {x=1, x=2}"] matches some (.noMatchingInit _)

-- With no expected type, what they hold is read first.
#guard rejection ["var p = {x=1}"] matches some (.invalidType _)
#guard rejection ["var p = {x=q}"] matches some (.unknownVariable _)
#guard rejection ["print({x=1})"] matches some (.typeMismatch ..)

-- They choose a declaration by its parameter, and take a type from an argument before them.
private def both := ["def g(p: Pt): print(p.y)", "def g(l: Ln): print(l.n)"]
#guard runMain ["g({x=1, y=2})", "g({Pt(1, 2), n=3})"] both == some (.finished ["2", "3"])
#guard rejection ["g({z=1})"] both matches some (.noMatchingInit _)

-- A `ref` parameter takes the new value, and a `mut` one does not.
#guard runMain ["g({x=1, y=2})"] ["def g(ref p: Pt): print(p.y)"] == some (.finished ["2"])
#guard rejection ["g({x=1, y=2})"] ["def g(mut p: Pt): p.x = 1"] matches some (.immutablePlace _)

-- The target of a `for` and of a comprehension may be an expression, which finds no place.
#guard rejection ["var a = 0", "for -a in [1]: pass"] matches some (.immutablePlace _)
#guard rejection ["for a, 1 + \"s\" in [(1, 2)]: pass"] matches some (.noMatchingMethod _)
#guard rejection ["print([a for (a, 1) in [(1, 2)]])"] matches some (.immutablePlace _)

end MojoGrimoireTest.Parse.NamedBraces
