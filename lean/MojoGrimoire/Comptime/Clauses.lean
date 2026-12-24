import MojoGrimoire.Comptime.Expression
import MojoGrimoire.Comptime.Captures

/-!
The clauses `for` of a comprehension, whose names stand for no value of
compile time.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Reads the clause `for` of a comprehension that binds `bound` to each element
of `source`: what follows, `rest`, stands in the loop that the clause is. No
comprehension runs at compile time. -/
def clauseStep (r : Reader) (sc : Scope) (f : Name) (bound source rest : Expr) : M Expr := do
  if sc.static then outside "a comprehension in compile-time code"
  let source ← r.expr sc source
  let (x, parts) := loopTarget ((loopBinding? f).getD .plain) bound
  let names := clauseNames f bound
  let inner := { sc with
    wrap := fun ss => sc.wrap [.whileLoop (.call f [source]) (.decl x .unknown none :: parts ++ ss)]
    names := names.map (·, .dynamic) ++ sc.names }
  let before := (← get).kept
  modify fun st => { st with kept := [] }
  let rest ← r.expr inner rest
  -- A variable of the clause ends with its loop.
  modify fun st => { st with kept := before ++ st.kept.filter fun (_, p) => !names.contains (rootOf p) }
  pure (.call f [bound, source, rest])

end MojoGrimoire.Comptime
