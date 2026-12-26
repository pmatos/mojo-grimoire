import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Parse.Operators
import MojoGrimoire.Check.TypeMembers

/-!
An expression where a type stands (#1596).

A place for a type holds any expression of compile-time code: in
`x: Int if big else Bool` a condition picks the type, and `x: 1 + 1` has a value
there, an error of its meaning and not of its form. An expression that is no
type in form, such as `List[Int]`, is a type named by its text in one pair of
parentheses, as the arguments in brackets of a declaration are kept
(`bracketText`). The pass over compile-time code finds what it is
(`MojoGrimoire.Comptime.typeExpression`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether the name `x` of a type is the text of an expression. -/
def isTypeExpression (x : Name) : Bool := x.startsWith "("

/-- Whether an expression that starts with the token `t` has not the form of a
type. A number alone is one that the reader of types knows (`literalTy`). -/
def startsNoType : Tok → Bool
  | .float _ | .str _ => true
  | .sym s => ["-", "+", "~", "[", "{"].contains s
  | .ident x => ["not", "True", "False", "ref", "var"].contains x
  | _ => false

/-- Whether the token `t` after a type makes it the start of a longer
expression. -/
def goesOnAfterType : Tok → Bool
  | .sym s => s == "(" || s == "[" || (compOps.lookup s).isSome || (binaryLevels.flatten.lookup s).isSome || (powOps.lookup s).isSome
  | .ident x => ["if", "and", "or", "is", "var", "ref"].contains x
  | _ => false

/-- Reads an expression with `value` and gives the type named by its text. -/
def expressionAsType (value : P Expr) : P Ty := do
  let before := (← get).toks
  let _ ← value
  let read := before.take (before.length - (← get).toks.length)
  pure (.struct ("(" ++ spell none (← spelledNames (read.map (·.tok))) ++ ")"))

/-- The type that the text `members` after the type `t` gives, `.a.b`: its element for `.T`, and
otherwise one that names the member (`Check.memberOfApplied`). -/
def memberOfType (t : Ty) (members : String) : Ty :=
  match t, members with
  | .struct s, _ => if s.endsWith "]" then Check.memberOfApplied t members else .struct (s ++ members)
  | .list u, ".T" | .array u _, ".T" | .listIter u (.view _), ".T" => u
  | .fn (.cons _ _ u .nil) r _, ".T" => if appliedGeneric? r == some "Optional" then u else Check.memberOfApplied t ".T"
  | _, _ => Check.memberOfApplied t members

/-- Reads what stands in a place for a type: a type, with `type`, or another
expression, with `value`. A `&` goes on after the type unless `joined` holds, where the type is
the last part of one that a `&` joins to a trait. -/
def typeOrExpression (value : P Expr) (type : P Ty) (joined : Bool := false) : P Ty := do
  if (← peek).any startsNoType then return ← expressionAsType value
  let st ← get
  -- What begins as a type may be another expression, `x[0:1]`.
  let t ← try type catch err =>
    set st
    let t ← try expressionAsType value catch _ => throw err
    return t
  unless (← peek).any fun u => goesOnAfterType u && !(joined && u == .sym "&") do return t
  set st
  expressionAsType value

end MojoGrimoire.Parse
