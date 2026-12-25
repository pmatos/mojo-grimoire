import MojoGrimoire.Comptime.Called

/-!
The patterns for a case of a type with parameters (#1810). Such a pattern names
the type with its arguments, without them or as `Self`, and stands for the case
in all three (`tests/sweep/generic-cases/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The type with cases and parameters that a pattern names as `s`, whichever
arguments it writes: the pattern matches a value of the type with any others
too (#1810). -/
def casesNamed? (r : Reader) (sc : Scope) (s : Name) : M (Option Name) := do
  if s == "Self" then
    let some (.type (.struct x)) ← r.known sc (.var s) | return none
    return ((← get).out.cases.find? (·.name == x)).bind fun t => if t.origin == "" then none else some t.origin
  -- An `Optional` alone is one of any type.
  if s == "Optional" && (← r.known sc (.var s)).isNone then return some s
  let p := (← get).source
  let g := (nameParts s).elim s (·.1)
  pure (if p.cases.any (·.name == g) && (signature? p g).isSome then some g else none)

/-- The pattern `f(args)` for a case, when it names a type with parameters
(`casesNamed?`). -/
def casePattern? (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M (Option Expr) := do
  match f, args with
  | "$member", [.place (.field (.var s) c)] =>
    pure ((← casesNamed? r sc s).map fun g => .call f [.place (.field (.var g) c)])
  | "$case", .list t [] :: ps | "$case()", .list t [] :: ps =>
    let some s := (match t with
      | .struct s => some s
      | .fn _ t _ => appliedGeneric? t
      | _ => none) | return none
    let some g ← casesNamed? r sc s | return none
    pure (some (.call f (.list (.struct g) [] :: (← ps.mapM (r.expr sc)))))
  | _, _ => pure none

end MojoGrimoire.Comptime
