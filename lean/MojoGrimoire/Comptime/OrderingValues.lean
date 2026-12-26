import MojoGrimoire.Comptime.Names

/-!
The orderings of atomic operations that a program computes (#1906).

`a.load[ordering=e]()` takes any value of the type `Ordering` that is known at compile
time. Its number stands in the program that runs. The rule is in
`tests/sweep/atomics/README.md`.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The number of the ordering that the value `e` is, if it is known: the first field of an
`Ordering`, which no program can name. -/
def orderingOf? : Expr → Option Int
  | .call "Ordering" [.int k, _] => some k
  | _ => none

/-- The number of the ordering `e` in the scope `sc`. Where a parameter in brackets
stands for any ordering, nothing is refused, and the default stands for it. A value of another
type, or one that is only known as the program runs, fits no form of an operation: a text
stands for it. -/
def orderingStep (r : Reader) (sc : Scope) (e : Expr) : M Expr := do
  if e matches .int _ | .str _ | .bool _ then return .str ""
  -- No type is expected in the arms of a conditional.
  if let .call "$if" [_, a, b] := e then
    if [a, b].any fun | .call f _ => f == expectedMember | _ => false then reject sc .caseWithoutType
  if (← r.known sc (if let .place p := e then p else .var "")) matches some .dynamic | some (.held _) then return .str ""
  match ← r.meaning sc (.struct "Ordering") e with
  | .value v t =>
    if let some k := orderingOf? v then return .int k
    if t == .unknown then return v
    if (← get).checking then return .int 4
    return .str ""
  | _ => return .str ""

end MojoGrimoire.Comptime
