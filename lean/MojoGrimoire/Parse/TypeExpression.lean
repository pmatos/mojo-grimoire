import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Parse.Operators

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

/-- Reads what stands in a place for a type: a type, with `type`, or another
expression, with `value`. A `&` goes on after the type unless `joined` holds, where the type is
the last part of one that a `&` joins to a trait. -/
def typeOrExpression (value : P Expr) (type : P Ty) (joined : Bool := false) : P Ty := do
  if (← peek).any startsNoType then return ← expressionAsType value
  let st ← get
  let t ← type
  unless (← peek).any fun u => goesOnAfterType u && !(joined && u == .sym "&") do return t
  set st
  expressionAsType value

end MojoGrimoire.Parse
