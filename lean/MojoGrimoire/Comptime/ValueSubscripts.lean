import MojoGrimoire.Comptime.ParameterParts

/-!
Subscripts of a constant with several indices, or with named ones.

`x[a, b]` is read as a name with arguments in brackets, since it mostly gives the
parameters of a declaration. Where `x` is a constant or a parameter in brackets, the
brackets are indices, and its `__getitem__` reads them (#2047).
-/

namespace MojoGrimoire.Comptime

open Core Parse

/-- The subscript that the name `x[a, b]` or `x[k=a]` is, when `x` is a constant or a
parameter that stands for a value. -/
def valueSubscript? (r : Reader) (sc : Scope) (p : Place) : M (Option Place) := do
  let .var x := p | return none
  let some (h, [.brackets args]) := nameParts x | return none
  if args matches [(none, _)] then return none
  match ← r.known sc (.var h) with
  | some (.value ..) | some (.held _) => pure ()
  | _ => return none
  let one : BracketArg → Expr
    | (some k, e) => keywordArg k e
    | (none, e) => e
  return some (.index (.var h) (indices (args.map one)))

end MojoGrimoire.Comptime
