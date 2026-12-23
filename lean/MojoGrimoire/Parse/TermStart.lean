import MojoGrimoire.Check.PreludeAttributes
import MojoGrimoire.Parse.Operators
import MojoGrimoire.Parse.Parser

/-!
What starts a term of an expression, and what belongs to its first token: the
tokens that can start one, a field read of the name `List`, and the string
literals after the first one of a run (`MojoGrimoire.Parse.Expr`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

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

end MojoGrimoire.Parse
