import MojoGrimoire.Check.OperatorNames
import MojoGrimoire.Core.Chain
import MojoGrimoire.Parse.NamedBraces

/-!
An argument with no type of its own in a call of the library (#1595), a member `.c` or
braces with names `{x=1}`.

A function that is declared several times cannot tell which declaration is meant. One declared
once, for a value of any type, cannot tell which type that is: braces fit none, and `.c` leaves
its parameter open. `String(.c)`, `Bool(.c)` and `repr(.c)` look the member up in the type of one of their
declarations, and the numbers have two that `.c` fits. `raise` makes an `Error`, and `return` without a
result type `None` (`tests/sweep/member-types/README.md`, `tests/sweep/named-braces/README.md`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- The name of the member that the expression starts with, and whether it is called. -/
def startName? : Expr → Option (Name × Bool)
  | .call f (.str c :: _) => some (c, f == caseOfExpected true)
  | .place p | .transfer p | .copy p | .method p _ _ => placeStartName? p
  | .callValue _ c _ => startName? c
  | _ => none

/-- `startName?` for a place. -/
def placeStartName? : Place → Option (Name × Bool)
  | .deref _ e => startName? e
  | .field p _ | .index p _ | .transferred p => placeStartName? p
  | .var _ => none
end

/-- The call that looks up in the type `t` the member that `e` starts with, which `t` lacks. -/
def absentMember (t : Name) (e : Expr) : Expr :=
  .call (CaseFault.member t (((startName? e).map (·.1)).getD "")).callee []

/-- What the call of `f` stands for whose argument `e` is a member `.c`, or starts with one, where `f` has no type
for it. -/
def memberArgument? (f : Name) (e : Expr) : Option Expr :=
  if ["abs", "hash"].contains f then some (.call (CaseFault.unbound f).callee []) else
  if ["len", "pow", "round", "ord", "min", "max", "Optional", "List"].contains f then some (.call (noMatchName f) []) else
  if f == "String" then some (absentMember "StringSpan" e) else
  if ["Bool", "repr"].contains f then some (absentMember "None" e) else
  if (NumTy.ofName? f).isSome then some (.call (ambiguousName (f ++ ".__init__")) []) else none

/-- What the call of `f` stands for with braces with names that hold the values `es` among its arguments. -/
def bracesArgument? (f : Name) (es : List Expr) : Option Expr :=
  if ["abs", "hash"].contains f then some (.call chainMisfit es) else
  if ["len", "pow", "round", "min", "max", "String", "Bool", "repr"].contains f || (NumTy.ofName? f).isSome then
    some (.call (noMatchName f) es) else none

/-- What stands for the operand `e` of `raise`, `typed` once it is inferred, where it takes the type `Error`. -/
def raisedOperand (e : Expr) (typed : Expr) : Expr :=
  if startsExpected e then absentMember "Error" e else match typed with
  | .call _ es => if isUntypedBraces typed then .call (noMatchName "Error") es else e
  | _ => e

end MojoGrimoire.Parse
