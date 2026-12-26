import MojoGrimoire.Parse.OverloadCalls

/-!
Constants of the collections of the library (#1689): the value is made from its fields.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The callee that stands for a value of a type of the library made from its fields, as a
constant of it is (#1689): its first argument is an empty list literal of that type, and
the others are the values of the fields. -/
def wholeCall : Name := "$whole"

/-- The method that makes such a value, which the types of dictionaries, their
pairs, sets, counters and deques have. A name `_x` of their text stands for `$x`. -/
def wholeMethod : Name := "$whole"

/-- What a call of `wholeCall` stands for, whose arguments `elements` gives. -/
def wholeValue (prog : Program) (exp : Ty) (elements : List Ty → List (Expr × Option Ty)) : Option (Expr × Option Ty) := do
  let t := ((elements []).head?.bind (·.2)).getD exp
  let .struct s := t | none
  let sd ← findStruct prog s
  pure (.call (methodCallee (typeName t) wholeMethod)
    ((elements (.unknown :: sd.fields.map (·.2))).tail.map (borrowedTransfer ·.1)), some t)

end MojoGrimoire.Parse
