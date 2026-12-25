import MojoGrimoire.Comptime.Expression
import MojoGrimoire.Comptime.Captures

/-!
The clauses `for` of a comprehension, whose names stand for no value of
compile time.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether each of the comparisons `links` of a chain holds, where `middle` is the
operand before the first, if all are known. -/
def linksHold? (middle : Expr) : List Expr → Option Bool
  | [] => some true
  | .binary op _ b :: links => do
    let .bool x := plainNorm (.binary op middle b) true | none
    return x && (← linksHold? b links)
  | _ => none

/-- The call of `f` with the arguments `args`: the truth of a chain of comparisons that
are all known, as `2 < N < 9` of a constant `N`. A chain with one that is not known
is as it was. A comprehension with an error in it is that error alone. -/
def knownChain (f : Name) (args : List Expr) : Expr :=
  let known : Option Bool := match args with
    | .binary op a b :: links =>
      if f == chainCall then linksHold? a (.binary op a b :: links) else none
    | _ => none
  let error := if f == compCall then markIn? args else none
  error.getD (known.elim (.call f args) .bool)

/-- What a loop over `source` is when that stands for an error, as a constant that
the running program cannot have: the error alone. -/
def loopError? (source : Expr) : Option Stmt := (markIn? [source]).map .discard

/-- Reads the clause `for` of a comprehension that binds `bound` to each element
of `source`: what follows, `rest`, stands in the loop that the clause is. No
comprehension runs at compile time. -/
def clauseStep (r : Reader) (sc : Scope) (f : Name) (bound source rest : Expr) : M Expr := do
  if sc.static then outside "a comprehension in compile-time code"
  let source ← r.expr sc source
  if let some e := markIn? [source] then return e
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
