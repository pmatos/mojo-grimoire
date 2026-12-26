import MojoGrimoire.Parse.Constants
import MojoGrimoire.Check.ListedOperators

/-!
The parts of an entry with an operator in a list of traits (#1596), in the order in
which the program reads them (`MojoGrimoire.Check.ListedPart`). An entry whose
operators only join names that may all be traits has no error of an operator, and
stays a list of names.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The parts of the expression `e`, each operand before its operator, if it has only
names, members of names, types with arguments, literals and operators. The names in
`others` that have a type are constants with a literal for their value. -/
def listedParts (others : List (Name × Option Name)) : Expr → Option (List ListedPart)
  | .place (.var x) => some [named x]
  | .place (.field (.var x) m) => some [named x, .member m]
  | .place (.index (.var x) _) => some [.applied x]
  | .int _ => some [.literal "Int"]
  | .num _ => some [.literal "Float64"]
  | .str _ => some [.literal "String"]
  | .bool _ => some [.literal "Bool"]
  | .call f [.list t []] =>
    if f == typeCall then some [.applied ((Print.tyText t).takeWhile (· != '[')).toString] else none
  -- The operand on the right of `in` has the method.
  | .call f [a, b] => do
    if f == inCall then pure ((← listedParts others a) ++ (← listedParts others b) ++ [.binary "__contains__"]) else none
  | .unary op a => do pure ((← listedParts others a) ++ [.unary (unaryMethod op)])
  | .binary op a b => do
    let a ← listedParts others a
    let b ← listedParts others b
    -- `and` and `or` test each operand by itself.
    if op == .and || op == .or then pure (a ++ [.unary "__bool__"] ++ b ++ [.unary "__bool__"])
    else pure (a ++ b ++ [.binary (binaryMethod op)])
  | _ => none
where
  /-- The part that the name `x` is. -/
  named (x : Name) : ListedPart := match others.lookup x with
    | some (some t) => .literal t
    | _ => .name x

/-- Whether the parts `ps` have an operator or a member, and are no names that may all be
traits, joined by `&`. -/
def joinsNoTraits (ps : List ListedPart) : P Bool := do
  unless ps.any (· matches .member _ | .unary _ | .binary _) do return false
  ps.anyM fun
    | .name x => namesNoTrait x
    | .binary m => pure (m != "__and__")
    | _ => pure true

end MojoGrimoire.Parse
