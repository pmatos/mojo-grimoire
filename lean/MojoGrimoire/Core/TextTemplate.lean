import MojoGrimoire.Core.Syntax

/-!
The names that stand for a t-string (#1820).

As parsed, `t"a{x}b"` is a call of a callee that no program can name, with its
number in the program and then its
texts and the expressions of its holes as arguments, in the order of the
source: a text comes first and last, and one stands between two holes.

A t-string has a type of its own, `TString`. One that is written at once is the texts
and values that it writes. As a value, which a variable, another value or an argument
holds, it is a struct of the library with a field for each part, whose type names
the number and what the holes refer to.
-/

namespace MojoGrimoire.Core

/-- The callee of a t-string. -/
def templateCall : Name := "$tstring"

/-- The number of the t-string with the arguments `args` in its program. -/
def templateNumber : List Expr → Nat
  | .int k :: _ => k.toNat
  | _ => 0

/-- Whether `e` is a t-string. -/
def isTemplate : Expr → Bool
  | .call f _ => f == templateCall
  | _ => false

/-- The start of the callees that make t-strings as values, which no program can write. -/
def templatePrefix : String := "TString["

/-- The callee that makes the t-string numbered `k` as a value: no two t-strings have one type. -/
def numberedTemplate (k : Nat) : Name := s!"{templatePrefix}{k}]"

/-- The number of the t-string that the callee `s` makes (`numberedTemplate`), or 0. -/
def templateIndex (s : Name) : Nat := ((s.drop templatePrefix.length).dropEnd 1).toNat?.getD 0

/-- Whether `s` is the callee that makes a t-string as a value (`numberedTemplate`). -/
def isTemplateName (s : Name) : Bool := s.startsWith templatePrefix

/-- The name before the brackets of the types of the t-strings that another value holds. -/
def valueTemplate : Name := "_TString"

/-- Whether `t` is the type of a t-string that is a value. -/
def isTemplateTy : Ty → Bool
  | .struct s => s.startsWith (valueTemplate ++ "[")
  | _ => false

/-- The name that a program can import for the types of all t-strings, which the library has as a trait of theirs. -/
def templateTrait : Name := "TString"

/-- The text of the declaration of `templateTrait`. -/
def templateSourceTrait : String := s!"trait {templateTrait}(Movable, Writable):\n    pass\n"

end MojoGrimoire.Core
