import MojoGrimoire.Comptime.Questions
import MojoGrimoire.Comptime.TypeArguments

/-!
Types as the values that compile-time code compares (#1810). `T == U` asks
whether two types are the same. A type parameter has no other comparison, and
no tuple holds types (`tests/sweep/comptime-match/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What `a op b` is when it compares types: whether two are the same, or the
error of one that is a parameter beside something else. -/
def typesCompared? (r : Reader) (sc : Scope) (op : BinOp) (a b : Expr) : M (Option Expr) := do
  let left ← typeOrTraits? r sc a
  let right ← typeOrTraits? r sc b
  let st ← get
  match left, right with
  | some (.type t), some (.type u) =>
    if op == .eq || op == .ne then return some (← sameType t u (op == .eq))
    pure none
  | some (.type t), none =>
    if !st.isOpenType t then return none
    some <$> erroneous sc (.missingMethod (.struct "AnyType") (binaryMethod op))
  | none, some (.type t) =>
    if !st.isOpenType t then return none
    some <$> erroneous sc (if constantArg a || a matches .str _ then .noMatchingMethod (binaryMethod op)
      else .typeMismatch .unknown (.struct "AnyType"))
  | _, _ => pure none

/-- Rejects a tuple of the parts `es` when one of them is a type. -/
def noTypesInTuple (r : Reader) (sc : Scope) (es : List Expr) : M Unit := do
  for e in es do
    if (← typeOrTraits? r sc e) matches some (.type _) then reject sc (.noMatchingInit (.struct "Tuple"))

mutual
/-- What is wrong with the pattern `p` for a constant that is a type, which only
`==` with another type can match. -/
def typePatternError? : Expr → Option CheckError
  | .call "$case" [.list t [], _] =>
    some (if t == .unknown then .missingMethod (.struct "AnyType") "__eq__" else .valueAsType (Print.tyText t))
  | .call "$case()" (.list t [] :: _) => some (if t == .unknown then .caseWithoutType else .valueAsType (Print.tyText t))
  | .call "$tuple" _ => some (.invalidPattern "a tuple pattern for a type")
  | .call "$struct" _ => some (.invalidPattern "a struct pattern for a type")
  | .call "$elements" _ => some (.invalidPattern "a list pattern for a type")
  | .call "$or" ps | .call "$as" ps => firstTypeError? ps
  | _ => none

/-- `typePatternError?` for the first of the patterns that has one. -/
def firstTypeError? : List Expr → Option CheckError
  | [] => none
  | p :: ps => (typePatternError? p).or (firstTypeError? ps)
end

end MojoGrimoire.Comptime
