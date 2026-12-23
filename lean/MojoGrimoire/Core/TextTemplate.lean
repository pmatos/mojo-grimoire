import MojoGrimoire.Core.Syntax

/-!
The names that stand for a t-string (#1820).

As parsed, `t"a{x}b"` is a call of a callee that no program can name, with its
texts and the expressions of its holes as arguments, in the order of the
source: a text comes first and last, and one stands between two holes.

A t-string has a type of its own, `TString`. A t-string that is written at
once, or whose text is all that a program can see of it, is a struct that holds
its text. One that a variable holds refers to its parts, which are hidden
variables, and the name of its type says which.
-/

namespace MojoGrimoire.Core

/-- The callee of a t-string. -/
def templateCall : Name := "$tstring"

/-- Whether `e` is a t-string. -/
def isTemplate : Expr → Bool
  | .call f _ => f == templateCall
  | _ => false

/-- The start of the names of the types of t-strings, which no program can
write. -/
def templatePrefix : String := "TString["

/-- The name of the type of a t-string that is a value. -/
def templateName : Name := templatePrefix ++ "]"

/-- The name of the type of a t-string that is the element `i` of a list: no two
t-strings have one type. -/
def elementTemplate (i : Nat) : Name := s!"{templatePrefix}{i}]"

/-- The name of the hidden variable that holds, or refers to, the part `i` of
the t-string numbered `k`. -/
def templatePart (k i : Nat) : Name := s!"$part{k}.{i}"

/-- The name of the type of the t-string numbered `k` that has `n` parts. -/
def heldTemplate (k n : Nat) : Name := s!"{templatePrefix}{k},{n}]"

/-- Whether `s` names the type of a t-string. -/
def isTemplateName (s : Name) : Bool := s.startsWith templatePrefix

/-- The parts of the t-string whose type is named `s`, when a variable holds
it. -/
def templateParts? (s : Name) : Option (List Name) := do
  guard (isTemplateName s)
  let [k, n] := (((s.drop templatePrefix.length).dropEnd 1).toString.splitOn ",").filterMap (·.toNat?) | none
  return (List.range n).map (templatePart k)

/-- Whether `s` names the type of a t-string that is a value. -/
def isTemplateValue (s : Name) : Bool := isTemplateName s && (templateParts? s).isNone

end MojoGrimoire.Core
