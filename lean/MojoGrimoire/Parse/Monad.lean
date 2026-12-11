import MojoGrimoire.Parse.Lexer
import MojoGrimoire.Core.Program

/-!
The parser's monad and its token helpers.

The parser reads tokens from the front of a list and may fail with a
syntax error at the line of the token it stopped at. It also records where
each statement starts, and where each function is declared.

This module is machinery of the implementation, not part of the language,
so the spec does not render it (`docs/decisions/spec.md#what-the-spec-is`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- A function as declared: the struct whose member it is, if any, the line
of its `def` and the function. A second `__init__` or `__deinit__` of a
struct replaces the first in the program, but each keeps its declaration
here, for the check of overloads (`MojoGrimoire.Parse.Subset`). -/
structure Declared where
  owner : Option Name
  line : Nat
  decl : FunDecl

/-- The parser's state: the tokens left to read; the lines where the
statements of the function being read start, last first; each function
read so far, with those lines in order, last first; and each function
declared so far, last first. The check of the constructs outside the
subset reports a line from them (`MojoGrimoire.Parse.Subset`). It also
holds the indentation of the block being read, `block`; the context of a
`;` that starts a line, `ctx`, the indentation of the innermost `if`,
`def` or `struct` around it, past which the `;` must stand (#906); and
whether the block about to be read is a function's body, whose first
string literal alone on its line is its docstring, `doc`. -/
structure PState where
  toks : List Token
  lines : List Nat
  bodies : List (FunDecl × List Nat)
  declared : List Declared := []
  block : Nat := 0
  ctx : Nat := 0
  doc : Bool := false

/-- The parser's monad: its state, and failure with a syntax error. -/
abbrev P := StateT PState (Except SyntaxError)

/-- The next token, if any. -/
def peek : P (Option Tok) := do pure ((← get).toks.head?.map (·.tok))

/-- The token after the next one, if any. -/
def peek2 : P (Option Tok) := do pure ((← get).toks.drop 1 |>.head? |>.map (·.tok))

/-- The token after the next two, if any. -/
def peek3 : P (Option Tok) := do pure ((← get).toks.drop 2 |>.head? |>.map (·.tok))

/-- Runs `p` with the indentation of the block being read set to `col`, and
then restores it. -/
def withBlock {α : Type} (col : Nat) (p : P α) : P α := do
  let old := (← get).block
  modify fun s => { s with block := col }
  let r ← p
  modify fun s => { s with block := old }
  pure r

/-- Runs `p` with the context of a `;` that starts a line set to the
indentation of the block being read, where the `if`, `def` or `struct`
that `p` reads stands, and then restores it. -/
def withCtx {α : Type} (p : P α) : P α := do
  let old := (← get).ctx
  modify fun s => { s with ctx := s.block }
  let r ← p
  modify fun s => { s with ctx := old }
  pure r

/-- Says whether the block about to be read is a function's body, and
clears it, so that the blocks inside are not. -/
def takeDoc : P Bool := do
  let d := (← get).doc
  modify fun s => { s with doc := false }
  pure d

/-- The line of the next token. -/
def curLine : P Nat := do pure ((← get).toks.head?.map (·.line) |>.getD 0)

/-- Records that a statement starts at the next token. -/
def markStmt : P Unit := do
  let l ← curLine
  modify fun s => { s with lines := l :: s.lines }

/-- Fails with a syntax error at the next token. -/
def fail {α : Type} (message : String) : P α := do throw ⟨← curLine, message⟩

/-- Reads the next token. -/
def next : P Tok := do
  match (← get).toks with
  | t :: rest => modify (fun s => { s with toks := rest }); pure t.tok
  | [] => fail "unexpected end of file"

/-- Whether the next token is the symbol `s`. -/
def atSym (s : String) : P Bool := do pure ((← peek) == some (.sym s))

/-- Whether the next token is the name or keyword `k`. -/
def atKw (k : String) : P Bool := do pure ((← peek) == some (.ident k))

/-- Reads the symbol `s` if it is next, and says whether it was. -/
def acceptSym (s : String) : P Bool := do
  if ← atSym s then let _ ← next; pure true else pure false

/-- Reads the keyword `k` if it is next, and says whether it was. -/
def acceptKw (k : String) : P Bool := do
  if ← atKw k then let _ ← next; pure true else pure false

/-- Reads the symbol `s`, or fails. -/
def expectSym (s : String) : P Unit := do
  unless ← acceptSym s do fail s!"expected `{s}`"

/-- Reads the keyword `k`, or fails. -/
def expectKw (k : String) : P Unit := do
  unless ← acceptKw k do fail s!"expected `{k}`"

/-- Reads the end of a logical line, or fails. -/
def expectNewline : P Unit := do
  unless (← peek) == some .newline do fail "expected the end of the line"
  let _ ← next

/-- Skips the ends of empty logical lines. -/
def skipNewlines : Nat → P Unit
  | 0 => pure ()
  | fuel + 1 => do if (← peek) == some .newline then let _ ← next; skipNewlines fuel

/-- Reads the end of a line and a `;` that starts the next one, past the
context `ctx`, if both are next, and says whether they were: the `;`
continues the simple statements of the line before (#906). -/
def acceptLineSemi : P Bool := do
  match ← peek, ← peek2 with
  | some .newline, some (.lineSemi c) =>
    if c > (← get).ctx then
      let _ ← next
      let _ ← next
      pure true
    else pure false
  | _, _ => pure false

end MojoGrimoire.Parse
