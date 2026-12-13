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

The compiler reports an error in the text of a file before an earlier
error of a declaration, but a dedent to no enclosing indentation in the
order of the file (#1035). So `Lexed` keeps the two apart: the first stops
the tokens, and the second lets them go on, with the line indented as it
is.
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

/-- What the lexer reads of a file: its tokens; the error that stopped
them, if any, such as a string with no closing quote; and the first dedent
to no enclosing indentation, if any. -/
structure Lexed where
  tokens : List Token
  fileError : Option SyntaxError := none
  layoutError : Option SyntaxError := none

/-- The symbols, longest first, so that `->` is read before `-`. -/
def symbols : List String :=
  ["->", "//", "==", "!=", "<=", ">=", "+=", "-=", "*=", "(", ")", "[", "]", ",", ":", ";",
   ".", "=", "+", "-", "*", "%", "<", ">", "^", "@"]

/-- Whether `c` may start a name. -/
def isNameStart := Core.Name.isStart

/-- Whether `c` may continue a name. -/
def isNameChar := Core.Name.isContinue

/-- The tokens of the characters `cs` of one line, given the bracket depth
before them, with the bracket depth after them, or, when a `"""` string
is still open at their end, the line where it opens. A `"""` string may
hold line breaks: the tokens after it are on the line where it closes.
Each step reads at least one character, so `fuel`, the number of
characters, is enough. -/
def lexChars (line : Nat) : Nat → List Char → Nat →
    Except SyntaxError (Sum Nat (List Token × Nat))
  | _, [], depth => pure (.inr ([], depth))
  | 0, _ :: _, _ => throw ⟨line, "a line too long to read"⟩
  | fuel + 1, c :: cs, depth =>
    let nextAt (line' : Nat) (t : Tok) (rest : List Char) (depth' : Nat) := do
      match ← lexChars line' fuel rest depth' with
      | .inr (toks, d) => pure (.inr (⟨t, line⟩ :: toks, d))
      | .inl l => pure (.inl l)
    let next := nextAt line
    if c == ' ' || c == '\t' || c == '\r' then lexChars line fuel cs depth
    else if c == '#' then pure (.inr ([], depth))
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
      | none => pure (.inl line)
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
before them, with the bracket depth after them, or, when a `"""` string
is still open at their end, the line where it opens. -/
def lexLine (line : Nat) (cs : List Char) (depth : Nat) :
    Except SyntaxError (Sum Nat (List Token × Nat)) :=
  lexChars line cs.length cs depth

/-- The indentation of a line: its leading spaces. -/
def indentation (cs : List Char) : Nat := (cs.takeWhile (· == ' ')).length

/-- Whether a line is blank or holds only a comment. -/
def isBlank (cs : List Char) : Bool :=
  match cs.dropWhile (fun c => c == ' ' || c == '\t' || c == '\r') with
  | [] => true
  | c :: _ => c == '#'

/-- Whether `"""` occurs in the characters of a line: only such a line can
close a `"""` string. -/
def hasTripleQuote : List Char → Bool
  | '"' :: '"' :: '"' :: _ => true
  | _ :: cs => hasTripleQuote cs
  | [] => false

/-- A logical line that a `"""` string may leave open: the line `line`
where it starts, its characters read so far, and, reversed, the characters
of the lines after them that no `"""` closed; the tokens of its layout;
the stack of indentations and the bracket depth after its layout; the
line where the open string opens; and the error of its layout, if its
dedent matches no indentation. -/
structure OpenLine where
  line : Nat
  chars : List Char
  held : List Char
  layout : List Token
  stack : List Nat
  depth : Nat
  opened : Nat
  misindent : Option SyntaxError

/-- The tokens that end a file at the line `n`, given the stack of
enclosing indentations. -/
def closeFile (n : Nat) (stack : List Nat) : List Token :=
  (stack.dropLast.map fun _ => ⟨.dedent, n⟩) ++ [⟨.newline, n⟩]

/-- The tokens of the lines `lines`, numbered from `n`, given the stack of
enclosing indentations and the bracket depth, and the logical line that a
`"""` string left open, if any, which the next line continues, whatever
it holds. A line inside brackets continues the logical line before it, and
so does a line whose first character is `;`, as far as the layout goes:
its indentation is the column of its `lineSemi`. A line that holds no
`"""` leaves an open string open, so the logical line is read again only
at a line that holds one. A line that dedents to no enclosing indentation
closes the deeper blocks and opens one at its own, so that it is in no
block of the file scope. An error in a line's characters ends the tokens
before that logical line. -/
def lexLines : List String → Nat → List Nat → Nat → Option OpenLine → Lexed
  | [], n, stack, _, some o =>
    { tokens := closeFile n stack, fileError := some ⟨o.opened, "unterminated string"⟩ }
  | [], n, stack, _, none => { tokens := closeFile n stack }
  | l :: ls, n, stack, depth, pending =>
    let cs := l.toList
    let o : Option OpenLine :=
      match pending with
      | some o => some { o with held := cs.reverse ++ '\n' :: o.held }
      | none =>
        let fresh (chars : List Char) (layout : List Token) (stack' : List Nat) (d : Nat)
            (misindent : Option SyntaxError := none) : Option OpenLine :=
          some ⟨n, chars, [], layout, stack', d, n, misindent⟩
        let col := indentation cs
        if isBlank cs then none
        else if depth > 0 then fresh cs [] stack depth
        else match cs.drop col with
          | ';' :: rest => fresh rest [⟨.lineSemi col, n⟩] stack 0
          | _ =>
            let top := stack.headD 0
            if col > top then fresh cs [⟨.indent col, n⟩] (col :: stack) 0
            else if col == top then fresh cs [] stack 0
            else
              let dedents : List Token := (stack.takeWhile (· > col)).map fun _ => ⟨.dedent, n⟩
              let rest := stack.dropWhile (· > col)
              if rest.headD 0 == col then fresh cs dedents rest 0
              else fresh cs (dedents ++ [⟨.indent col, n⟩]) (col :: rest) 0
                (some ⟨n, "a dedent to no enclosing indentation"⟩)
    match o with
    | none => lexLines ls (n + 1) stack depth none
    | some o =>
      if pending.isSome && !hasTripleQuote cs then lexLines ls (n + 1) stack depth (some o) else
      let o := { o with chars := o.chars ++ o.held.reverse, held := [] }
      match lexLine o.line o.chars o.depth with
      | .error e => { tokens := closeFile n stack, fileError := some e }
      | .ok (.inl l) => lexLines ls (n + 1) stack depth (some { o with opened := l })
      | .ok (.inr (toks, d)) =>
        let nl : List Token := if d > 0 then [] else [⟨.newline, n⟩]
        let after := lexLines ls (n + 1) o.stack d none
        { after with
          tokens := o.layout ++ toks ++ nl ++ after.tokens
          layoutError := o.misindent <|> after.layoutError }

/-- The tokens of a `.mojo` file, with its errors. -/
def lexAll (source : String) : Lexed :=
  lexLines (source.splitOn "\n") 1 [0] 0 none

/-- The tokens of a `.mojo` file that has no error in its text or its
layout. -/
def lex (source : String) : Except SyntaxError (List Token) :=
  let lexed := lexAll source
  match lexed.fileError <|> lexed.layoutError with
  | some e => throw e
  | none => pure lexed.tokens

end MojoGrimoire.Parse
