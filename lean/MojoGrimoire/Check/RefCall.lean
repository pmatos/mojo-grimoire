import MojoGrimoire.Check.Methods
import MojoGrimoire.Check.Loc
import MojoGrimoire.Check.Transfer

/-!
Which calls can supply a place, for both bindings and projections.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the test `e` has an error that the compiler reports as it types
`e`, before `e` is no reference: an operand of `not`, `and` or `or`, at
any depth of them, that is a call whose callee's resolution fails
(`calleeResolution`), such as the `__bool__` of a struct of the wrong
number of operands, a method called on a place whose resolution fails, or
a place of a struct whose `__bool__` has such an error (`structMisfit`,
#231). So is a call that two overloads fit equally well, which reports
`ambiguousCall` (#761). The left operand of `and` or `or` is looked at
first, and the right one only when the left has no such error, as the
compiler types them. -/
def testMisfit (prog : Program) : Expr → CheckM Bool
  | .call f _ => do pure (calleeResolution prog (← get).resolved f matches .error _ || isAmbiguousName f)
  | .method p m _ => do pure ((structMisfit prog (← get).resolved (← placeTy prog p) m).isSome || isAmbiguousName m)
  | .place p => do pure (structMisfit prog (← get).resolved (← placeTy prog p) "__bool__").isSome
  | .unary .not a | .withDrops a _ _ _ => testMisfit prog a
  | .binary op a b => do
    if op == .and || op == .or then do
      if ← testMisfit prog a then pure true else testMisfit prog b
    else pure false
  | _ => pure false

/-- Whether the call `e` is checked as a reference: a call of a function or
method that returns one. A call of a name that a variable in scope hides
is checked as a call, which rejects it (#176). So is a call whose
callee's resolution fails, such as an operator method of the wrong number
of operands, which reports that before the missing origin (#231), a
method that the receiver's type lacks, such as a
call of a field (#196), and a method called with another number of
arguments than it takes, such as `xs.copy(1)` (#410). So is a test with
`not`, `and` or `or` whose resolution fails (`testMisfit`). So is a call
that two overloads fit equally well, which reports `ambiguousCall` after
its arguments' own errors (#761). A call with releases
around it (`withDrops`), which elaboration makes when a value dies at the
call, is checked as the call is, at any depth of releases (#38). Any other
expression is no reference. -/
def refCall (prog : Program) : Expr → CheckM Bool
  | .call f _ => do
    if (← findVar f).isSome || misfit (← get).resolved f || isAmbiguousName f then return true
    pure (callSig prog f matches .ok ⟨_, _, _, some _, _⟩)
  | .method p m args => do
    let t ← placeTy prog p
    if (structMisfit prog (← get).resolved t m).isSome then return true
    match methodSig prog t m args.length with
    | .ok ⟨_, _, _, some _, _⟩ | .error _ => pure true
    | .ok sig => pure (sig.params.length != args.length)
  | .withDrops e _ _ _ => refCall prog e
  | e@(.unary .not _) | e@(.binary .and _ _) | e@(.binary .or _ _) => testMisfit prog e
  | _ => pure false
where
  /-- Whether the resolution of the callee of `f` fails, which the call
  reports before it has no memory origin (`calleeResolution`). -/
  misfit (resolved : List Name) (f : Name) : Bool := calleeResolution prog resolved f matches .error _

/-- A successful list search supplies fresh mutable integer storage.
It is the one value-producing receiver admitted by the subset. -/
def searchReceiver (prog : Program) : Expr → CheckM Bool
  | .method p m _ => do
    pure (searchResult (← operandTy prog (.place p)) m)
  | .withDrops e .. => searchReceiver prog e
  | _ => pure false

/-- Locating the result checks the arguments but leaves a read of
the result's origins to the use of the place. -/
def locating (sig : Signature) : Signature := { sig with origin := none }

mutual
/-- The places that `e` moves when it is a literal that is held in a temporary, those of the
literals in it included. It is built where it stands, so they are uninitialized afterwards. -/
def heldLiteralMoves : Expr → List Place
  | .list _ es => literalTransfers es ++ heldLiteralsMoves es
  | .withDrops e .. | .temp _ e => heldLiteralMoves e
  | _ => []

/-- `heldLiteralMoves` for each of the elements `es`. -/
def heldLiteralsMoves : List Expr → List Place
  | [] => []
  | e :: es => heldLiteralMoves e ++ heldLiteralsMoves es
end

/-- Validate a reference at the point where a postfix needs the
location. A failure to resolve the receiver or arguments comes from
the call itself, just as at a binding. The result is fresh even if
an earlier operand, a loop iteration or the call itself changed a list it
points into, and so is a pointer that the call returns.
Other references to that list stay invalid. A literal, an operator's
result or any other call that returns a value is held in a temporary,
whose members are named like a place's (#238, #1599). -/
def checkDeref (prog : Program) (key : Name) (e : Expr) (check : CheckM Ty) : CheckM Unit := do
  let value := (e matches .str _ | .binary ..) || (← searchReceiver prog e) || !(← refCall prog e)
  withSlotted false (discard check)
  for q in heldLiteralMoves e do markMoved prog q
  unless value || (← locOf prog e).isSome do throw (CheckError.notAPlace (calleeOf e))
  modify fun s => { s with stale := s.stale.erase key }

/-- Whether the place `p` is a part of a value that a call returns, held
in a temporary: its root is a call that returns no reference. -/
def valueRooted (prog : Program) : Place → CheckM Bool
  | .deref _ e => do pure !(← refCall prog e)
  | .field p _ | .index p _ | .transferred p => valueRooted prog p
  | .var _ => pure false

end MojoGrimoire.Check
