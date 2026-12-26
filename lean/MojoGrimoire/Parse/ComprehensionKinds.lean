import MojoGrimoire.Core.Comprehension
import MojoGrimoire.Parse.DictValues

/-!
What a comprehension builds (#1826).

A comprehension starts with the empty value of its type and gives what each
round makes to a method of it: `append` for a list, `add` for a set and
`__setitem__` for a dictionary (`MojoGrimoire.Core.compMethod`). Any type that has both
will do where it is expected.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What the hidden variable of a comprehension of the type `t` starts as: the
value that the type makes without an argument. A type that has none has no
method for the elements either. -/
def emptyValue : Ty → Option Expr
  | .list u => some (.list (.list u) [])
  | .struct s => some (.call s [])
  | _ => none

/-- Whether a value of the type `t` has the method `m` of a comprehension,
which is given `n` values. The error of a method that takes another number of
values is that of its call, and an unknown type is an error itself. -/
def fills (prog : Program) (t : Ty) (m : Name) (n : Nat) : Bool :=
  if t matches .list _ then m == "append" else
  match methodSig prog t m n with
  | .ok _ | .error (.arityMismatch ..) | .error (.noMatchingMethod _) | .error (.unknownStruct _) => true
  | .error _ => false

/-- Whether the expression `e` is a literal of a text, or several joined. -/
def textLiteral : Expr → Bool
  | .str _ => true
  | .binary .add a b => textLiteral a && textLiteral b
  | _ => false

/-- Whether the constant `e` is made of literals of numbers alone, which has no type
yet. A constant of compile time that was declared with a type has one. -/
def untypedNumber : Expr → Bool
  | .num (.literal _) => true
  | .num _ => false
  | .unary _ a => untypedNumber a
  | .binary _ a b => untypedNumber a && untypedNumber b
  | _ => true

/-- The type of the elements of a set, or of the keys of a dictionary, whose
comprehension makes them with `e`, if they can be that. A literal of a number
or a text cannot, since a comprehension does not give it the type of a variable.
`typed` gives the type of a variable that starts as an expression. -/
def compKey? (prog : Program) (typed : Expr → Option Ty) (e : Expr) : Option Ty :=
  (typed e).filter fun t =>
    (t == .bool || !(constantArg e && untypedNumber e || textLiteral e)) && keyTy prog t && copyingOf prog t != .none

/-- The type of a comprehension where none is expected, which gives the values
`es` to its method. -/
def compType? (prog : Program) (typed : Expr → Option Ty) (m : Name) : List Expr → Option Ty
  | [e] => if m == "append" then (typed e).map .list else
    (compKey? prog typed e).map fun t => .struct (appliedName "Set" [Print.tyText t])
  | [k, v] => do
    pure (.struct (appliedName "Dict" [Print.tyText (← compKey? prog typed k), Print.tyText (← typed v)]))
  | _ => none

/-- The values `es` that a comprehension gives to its method. None has a type from what
it goes into, so a member `.c` has none to be of (#1819). -/
def compValues (es : List Expr) : List Expr :=
  es.map fun e => if startsExpected e then .call CaseFault.untyped.callee [] else e

end MojoGrimoire.Parse
