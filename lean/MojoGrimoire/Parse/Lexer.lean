import MojoGrimoire.Core.Types

/-!
The lexer: from the text of a `.mojo` file to a list of tokens.

Mojo, like Python, marks blocks by indentation. The lexer turns the start of
each logical line into `newline`, and a change of indentation into `indent`
or `dedent`, so that the parser sees blocks as brackets. A line that is
empty or holds only a comment does not count. Inside parentheses or square
brackets, a line break does not end the line, and neither does one inside
a `"""` string, which may span lines (#939). A comment runs from `#` to
the end of the line. A line whose first character is `;` changes no
indentation: its `;` is `lineSemi`, with the line's indentation, which the
parser takes as the end of the simple statement on the line before, or
rejects, as the compiler does (#906).
-/

namespace MojoGrimoire.Parse

/-- A token: a name or keyword, an integer literal, a string literal, a
symbol, a `;` that starts a line, with the line's indentation, the end of a
logical line, or a change of indentation, an `indent` with the new
indentation. -/
inductive Tok where
  | ident (name : String)
  | int (value : Nat)
  | str (value : String)
  | sym (s : String)
  | lineSemi (col : Nat)
  | newline
  | indent (col : Nat)
  | dedent
  deriving DecidableEq, Repr

/-- A token and the line it starts on, counted from 1. -/
structure Token where
  tok : Tok
  line : Nat
  deriving DecidableEq, Repr

/-- An error in the text of a program, found by the lexer or the parser: its
line and what went wrong. -/
structure SyntaxError where
  line : Nat
  message : String
  deriving DecidableEq, Repr

/-- The symbols, longest first, so that `->` is read before `-`. -/
def symbols : List String :=
  ["->", "//", "==", "!=", "<=", ">=", "+=", "-=", "*=", "(", ")", "[", "]", ",", ":", ";",
   ".", "=", "+", "-", "*", "%", "<", ">", "^", "@"]

/-- Whether `c` may start a name. -/
def isNameStart := Core.Name.isStart

/-- Whether `c` may continue a name. -/
def isNameChar := Core.Name.isContinue

/-- The tokens of the characters `cs` of one line, given the bracket depth
before them, with the bracket depth after them, or `none` when a `"""`
string is still open at their end. A `"""` string may hold line breaks:
the tokens after it are on the line where it closes. Each step reads at
least one character, so `fuel`, the number of characters, is enough. -/
def lexChars (line : Nat) : Nat → List Char → Nat →
    Except SyntaxError (Option (List Token × Nat))
  | _, [], depth => pure (some ([], depth))
  | 0, _ :: _, _ => throw ⟨line, "a line too long to read"⟩
  | fuel + 1, c :: cs, depth =>
    let nextAt (line' : Nat) (t : Tok) (rest : List Char) (depth' : Nat) := do
      match ← lexChars line' fuel rest depth' with
      | some (toks, d) => pure (some (⟨t, line⟩ :: toks, d))
      | none => pure none
    let next := nextAt line
    if c == ' ' || c == '\t' || c == '\r' then lexChars line fuel cs depth
    else if c == '#' then pure (some ([], depth))
    else if c.isDigit then
      let digits := (c :: cs).takeWhile Char.isDigit
      let value := digits.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0
      next (.int value) ((c :: cs).dropWhile Char.isDigit) depth
    else if isNameStart c then
      let name := (c :: cs).takeWhile isNameChar
      next (.ident (String.ofList name)) ((c :: cs).dropWhile isNameChar) depth
    else if c == '"' && cs.take 2 == ['"', '"'] then
      let body := cs.drop 2
      let rec close : List Char → List Char → Option (List Char × List Char)
        | '"' :: '"' :: '"' :: rest, acc => some (acc.reverse, rest)
        | x :: rest, acc => close rest (x :: acc)
        | [], _ => none
      match close body [] with
      | some (text, rest) =>
        nextAt (line + text.count '\n') (.str (String.ofList text)) rest depth
      | none => pure none
    else if c == '"' then
      match cs.dropWhile (· != '"') with
      | _ :: rest => next (.str (String.ofList (cs.takeWhile (· != '"')))) rest depth
      | [] => throw ⟨line, "a string literal with no closing quote"⟩
    else
      match symbols.find? fun s => (c :: cs).take s.length == s.toList with
      | some s =>
        let depth' :=
          if s == "(" || s == "[" then depth + 1
          else if s == ")" || s == "]" then depth - 1
          else depth
        next (.sym s) ((c :: cs).drop s.length) depth'
      | none => throw ⟨line, s!"unexpected character {c}"⟩

/-- The tokens of the characters `cs` of one line, given the bracket depth
before them, with the bracket depth after them, or `none` when a `"""`
string is still open at their end. -/
def lexLine (line : Nat) (cs : List Char) (depth : Nat) :
    Except SyntaxError (Option (List Token × Nat)) :=
  lexChars line cs.length cs depth

/-- The indentation of a line: its leading spaces. -/
def indentation (cs : List Char) : Nat := (cs.takeWhile (· == ' ')).length

/-- Whether a line is blank or holds only a comment. -/
def isBlank (cs : List Char) : Bool :=
  match cs.dropWhile (fun c => c == ' ' || c == '\t' || c == '\r') with
  | [] => true
  | c :: _ => c == '#'

/-- Whether a line's first character is `;`: its `;` is `lineSemi`. -/
def startsWithSemi (cs : List Char) : Bool := (cs.dropWhile (· == ' ')).head? == some ';'

/-- A logical line that a `"""` string left open: the line `line` where it
starts, its characters so far, the tokens of its layout, and the stack of
indentations and the bracket depth after its layout. -/
structure OpenLine where
  line : Nat
  chars : List Char
  layout : List Token
  stack : List Nat
  depth : Nat

/-- The tokens of the lines `lines`, numbered from `n`, given the stack of
enclosing indentations and the bracket depth, and the logical line that a
`"""` string left open, if any, which the next line continues, whatever
it holds. A line inside brackets continues the logical line before it, and
so does a line whose first character is `;`, as far as the layout goes:
its indentation is the column of its `lineSemi`. -/
def lexLines : List String → Nat → List Nat → Nat → Option OpenLine →
    Except SyntaxError (List Token)
  | [], _, _, _, some o => throw ⟨o.line, "unterminated string"⟩
  | [], n, stack, _, none =>
    pure ((stack.dropLast.map fun _ => ⟨.dedent, n⟩) ++ [⟨.newline, n⟩])
  | l :: ls, n, stack, depth, pending => do
    let cs := l.toList
    let o : Option OpenLine ←
      match pending with
      | some o => pure (some { o with chars := o.chars ++ '\n' :: cs })
      | none =>
        if isBlank cs then pure none
        else if depth > 0 then pure (some ⟨n, cs, [], stack, depth⟩)
        else if startsWithSemi cs then
          pure (some ⟨n, (cs.dropWhile (· == ' ')).drop 1, [⟨.lineSemi (indentation cs), n⟩],
            stack, 0⟩)
        else
          let col := indentation cs
          let top := stack.headD 0
          if col > top then pure (some ⟨n, cs, [⟨.indent col, n⟩], col :: stack, 0⟩)
          else if col == top then pure (some ⟨n, cs, [], stack, 0⟩)
          else
            let popped := stack.takeWhile (· > col)
            let rest := stack.dropWhile (· > col)
            if rest.headD 0 != col then throw ⟨n, "a dedent to no enclosing indentation"⟩
            pure (some ⟨n, cs, popped.map fun _ => ⟨.dedent, n⟩, rest, 0⟩)
    match o with
    | none => lexLines ls (n + 1) stack depth none
    | some o =>
      match ← lexLine o.line o.chars o.depth with
      | none => lexLines ls (n + 1) stack depth (some o)
      | some (toks, d) =>
        let nl : List Token := if d > 0 then [] else [⟨.newline, n⟩]
        pure (o.layout ++ toks ++ nl ++ (← lexLines ls (n + 1) o.stack d none))

/-- The tokens of a `.mojo` file. -/
def lex (source : String) : Except SyntaxError (List Token) :=
  lexLines (source.splitOn "\n") 1 [0] 0 none

end MojoGrimoire.Parse
