import MojoGrimoire.Check.PointerMethods
import MojoGrimoire.Check.PreludeAttributes
import MojoGrimoire.Parse.Operators
import MojoGrimoire.Parse.RefCalls

/-!
What a chain of postfix forms reads from, for `MojoGrimoire.Parse.Expr`: the
term that it has read so far, and the tokens that decide how it goes on.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What a postfix chain has read so far: a place, or an expression. -/
inductive Term where
  | place (p : Place)
  | expr (e : Expr)

/-- The expression a term stands for: a place used as a value. -/
def Term.toExpr : Term → Expr
  | .place p => .place p
  | .expr e => e

/-- The place a postfix form reads from the term `t`: a place itself, or
the location that a call names, at the point of use. The result of an
operator is such a value only before a `member` or an index (#238, #1813).
Any other value is `message`. A call `f[a](…)` is one of a value only when `f` is no
function with parameters in brackets, and is then outside the subset
(`outsideValueCall`). -/
def Term.asPlace (message : String) (member := false) : Term → P Place
  | .place p => pure p
  | .expr e@(.call ..) | .expr e@(.method ..) | .expr e@(.copy ..) | .expr e@(.str _) => callPlace e
  | .expr e@(.unary ..) => if member then callPlace e else fail message
  | .expr e@(.callValue _ (.place (.index (.var _) _)) _) => callPlace e
  | .expr e@(.list (.listIter _ (.pointer ..)) _) => callPlace e
  | .expr e@(.listInit ..) | .expr e@(.list (.list _) []) => callPlace e
  | .expr e@(.binary ..) => if member then callPlace e else fail message
  | .expr _ => fail message

/-- The compiler's keywords that cannot start an expression: those of
`TokenKinds.def` that `isPrimaryExprStart` (`ParserExprs.cpp`) leaves out.
Every other name can. -/
def nonOperandKeywords : List String :=
  ["and", "as", "assert", "break", "case", "class", "continue", "del", "elif", "else",
   "except", "finally", "for", "from", "global", "if", "import", "in", "is", "match",
   "nonlocal", "or", "pass", "raise", "return", "struct", "trait", "try", "while", "with",
   "yield", "__extension", "__mlir_region", "__match", "__enum"]

/-- Whether the token `t` can start an expression, by the compiler's
`isPrimaryExprStart`, less `.`. Of its symbols, the lexer reads only these. -/
def startsOperand : Tok → Bool
  | .int _ | .float _ | .str _ => true
  | .ident x => !nonOperandKeywords.contains x
  | .sym s => ["+", "-", "~", "*", "(", "[", "{", "=="].contains s
  | .newline | .indent _ | .dedent => false

/-- Whether, after the name `List`, a field of it is next that the model
reads: a name that `List` lacks, or a member of `List` that an assignment,
augmented or not, follows. -/
def atListField : P Bool := do
  match ← peek, ← peek2 with
  | some (.sym "."), some (.ident a) =>
    if !Check.listAttributes.contains a then pure true
    else
      let assigned := match ← peek3 with
        | some (.sym s) => s == "=" || (augOps.lookup s).isSome
        | _ => false
      pure (Check.listImmutableMembers.contains a && assigned)
  | _, _ => pure false

/-- After the first string literal of an expression, join the decoded
text of every adjacent literal (#1205), from the one on the line `line`,
and give the line of the last. A docstring must still be a
single token, so only a primary expression reads a run. -/
def stringRest (s : String) (line : Nat) : List Token → String × Nat × List Token
  | ⟨.str t, l⟩ :: rest => stringRest (s ++ t) l rest
  | toks => (s, line, toks)

/-- The declaration that brackets after the place `p` name, as `applied`
reads them (`appliedPlace`). After a member they name a method only when a
call follows: in `m.cells[i, j]` they hold indices (#1740). -/
def appliedCallee (p : Place) (applied : P (Option Place)) : P (Option Place) := do
  let st ← get
  let q ← applied
  if p matches .var _ then return q
  if ← atSym "(" then return q
  set st
  return none

end MojoGrimoire.Parse
