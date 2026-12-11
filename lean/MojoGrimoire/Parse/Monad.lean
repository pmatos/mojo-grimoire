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
of its `def`, the function, and whether it declares `raises`, which the
program of the core calculus does not record. A second `__init__` or
`__deinit__` of a struct replaces the first in the program, but each keeps
its declaration here, for the check of overloads and of the calls that may
raise (`MojoGrimoire.Parse.Subset`). -/
structure Declared where
  owner : Option Name
  line : Nat
  decl : FunDecl
  raises : Bool

/-- The parser's state: the tokens left to read; the lines where the
statements of the function being read start, last first; each function
read so far, as declared, with those lines in order, last first; and each
function declared so far, last first. The check of the constructs outside
the subset reports a line from them (`MojoGrimoire.Parse.Subset`). -/
structure PState where
  toks : List Token
  lines : List Nat
  bodies : List (Declared × List Nat)
  declared : List Declared := []

/-- The parser's monad: its state, and failure with a syntax error. -/
abbrev P := StateT PState (Except SyntaxError)

/-- The next token, if any. -/
def peek : P (Option Tok) := do pure ((← get).toks.head?.map (·.tok))

/-- The token after the next one, if any. -/
def peek2 : P (Option Tok) := do pure ((← get).toks.drop 1 |>.head? |>.map (·.tok))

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

end MojoGrimoire.Parse
