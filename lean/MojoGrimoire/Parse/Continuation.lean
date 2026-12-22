import MojoGrimoire.Parse.Monad

/-!
The lines of a conditional expression (#1753).

A conditional `a if c else b` may stand on several lines with no
parentheses. Its `else` may start a line at the indentation of the
statement or deeper, its `if` only a line that is deeper, and what follows
either word may start any of these lines. Such a line continues the
statement: it opens no block, so the statement after it stands at the
indentation of the first line.
-/

namespace MojoGrimoire.Parse

/-- The tokens `toks` after the indent of a line that continues the
statement, without the dedent that closes it: the one after the line that
ends the statement. `depth` counts the blocks opened in between. There is
none when a line that is no part of the statement stands at the deeper
indentation. -/
def withoutDedent : Nat → List Token → Option (List Token)
  | 0, ⟨.dedent, _⟩ :: rest => some rest
  | depth + 1, t@⟨.dedent, _⟩ :: rest => (t :: ·) <$> withoutDedent depth rest
  | depth, t@⟨.indent _, _⟩ :: rest => (t :: ·) <$> withoutDedent (depth + 1) rest
  | 0, w@⟨.ident k, _⟩ :: t@⟨.newline, _⟩ :: rest =>
    if k == "if" || k == "else" then (w :: t :: ·) <$> withoutDedent 0 rest
    else if ends rest then (w :: ·) <$> withoutDedent 0 (t :: rest) else none
  | 0, t@⟨.newline, _⟩ :: rest => if ends rest then (t :: ·) <$> withoutDedent 0 rest else none
  | depth, t :: rest => (t :: ·) <$> withoutDedent depth rest
  | _, [] => none
where
  /-- Whether the line that starts with `rest` leaves the indentation, or
  continues the statement. -/
  ends : List Token → Bool
    | ⟨.dedent, _⟩ :: _ | ⟨.indent _, _⟩ :: _ | ⟨.newline, _⟩ :: _ | ⟨.ident "else", _⟩ :: _ => true
    | _ => false

/-- Reads the end of a line, when the statement goes on after it: when the
next word is one of `words`, which each say whether a line that starts with
the word may stand at the indentation of the statement, or whatever it is
when there are none. -/
def joinLine (words : List (String × Bool)) : P Unit := do
  let fits (deeper : Bool) (toks : List Token) : Bool := words.isEmpty || match toks with
    | ⟨.ident k, _⟩ :: _ => (words.lookup k).any (deeper || ·)
    | _ => false
  match (← get).toks with
  | ⟨.newline, _⟩ :: ⟨.indent _, _⟩ :: rest =>
    if fits true rest then
      match withoutDedent 0 rest with
      | some toks => modify fun s => { s with toks }
      | none => modify fun s => { s with toks := rest }
                fail "statement indentation must match the rest of the block"
  | ⟨.newline, _⟩ :: rest => if fits false rest then modify fun s => { s with toks := rest }
  | _ => pure ()

/-- Reads the `if` of a conditional, if it is next, and says whether it
was. -/
def acceptTernaryIf : P Bool := do
  joinLine [("if", false)]
  let found ← acceptKw "if"
  if found then joinLine []
  pure found

/-- Reads the `else` of a conditional, or fails. -/
def expectTernaryElse : P Unit := do
  joinLine [("else", true)]
  unless ← acceptKw "else" do
    fail "expected 'else' clause in ternary; add 'else' and the false branch"
  joinLine []

end MojoGrimoire.Parse
