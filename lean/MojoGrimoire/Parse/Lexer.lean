import MojoGrimoire.Core.Types
import MojoGrimoire.Parse.Decimal

/-!
The lexer: from the text of a `.mojo` file to a list of tokens.

Mojo, like Python, marks blocks by indentation. The lexer turns the start of
each logical line into `newline`, and a change of indentation into `indent`
or `dedent`, so that the parser sees blocks as brackets. A line that is
empty or holds only a comment does not count. Inside parentheses or square
brackets, a line break does not end the line, unless the next line is no
deeper than the statement and carries on what is complete
(`settleBreaks`, #1600), and neither does one inside
a triple-quoted or continued string (#939, #1009). A comment runs from `#` to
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

/-- A token: a name or keyword, an integer literal, a float literal, a
string literal, a symbol, a `;` that starts a line with its indentation,
the end of a logical line, or a change of indentation, an `indent` with
the new indentation. -/
inductive Tok where
  | ident (name : String)
  | int (value : Nat)
  | float (value : Decimal)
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
  ["**=", "//=", "<<=", ">>=", "->", "**", "//", "<<", ">>", "==", "!=", "<=", ">=", "+=", "-=",
   "*=", "/=", "%=", "&=", "|=", "^=", "(", ")", "[", "]", ",", ":", ";", ".", "=", "+", "-", "~",
   "*", "/", "%", "<", ">", "^", "@", "&", "|"]

/-- Whether `c` may start a name. -/
def isNameStart := Core.Name.isStart

/-- Whether `c` may continue a name. -/
def isNameChar := Core.Name.isContinue

/-- The value of a hexadecimal digit. Each caller also checks which
digits its base allows. -/
def digitValue (d : Char) : Nat :=
  if d.isDigit then d.toNat - '0'.toNat else 10 + (d.toLower.toNat - 'a'.toNat)

/-- Read an integer starting at the digit `first` (#1331), keeping the
exact value. A nonzero digit immediately after `0` is an error in the
text. A longer run of zeros and underscores ends before a nonzero digit,
leaving the two adjacent numbers to the grammar (#1035). -/
def scanInteger (line : Nat) (first : Char) (cs : List Char) :
    Except SyntaxError (Nat × List Char) := do
  let prefixed (base : Nat) (name : String) (ds : List Char) :
      Except SyntaxError (Nat × List Char) := do
    let missing : SyntaxError := ⟨line, s!"no digits specified for {name} literal"⟩
    let d :: ds := ds.dropWhile (· == '_') | throw missing
    unless inBase base d do throw missing
    let (value, rest) := digits base (digitValue d) ds
    -- At a decimal suffix the initial zero stands alone. The prefix
    -- letter starts the next name, so it is on the original line.
    match rest with
    | '.' :: _ | 'e' :: _ | 'E' :: _ | 'j' :: _ | 'J' :: _ => return (0, cs)
    | _ => return (value, rest)
  match first, cs with
  | '0', marker :: ds =>
    match marker.toLower with
    | 'b' => prefixed 2 "binary" ds
    | 'o' => prefixed 8 "octal" ds
    | 'x' => prefixed 16 "hex" ds
    | _ =>
      if marker.isDigit && marker != '0' then
        throw ⟨line, "decimal integer literals must not use leading zeros; add '0o' for octal literals"⟩
      return (0, cs.dropWhile fun c => c == '0' || c == '_')
  | _, _ => return digits 10 (digitValue first) cs
where
  inBase (base : Nat) (d : Char) : Bool := d.isHexDigit && digitValue d < base
  /-- Read the remaining digits and separators after the first digit. -/
  digits (base value : Nat) : List Char → Nat × List Char
    | [] => (value, [])
    | '_' :: rest => digits base value rest
    | c :: rest =>
      if inBase base c then digits base (base * value + digitValue c) rest
      else (value, c :: rest)

/-- Read the number whose first character is `c`, a digit, or a `.` before a
digit: an integer, or a float literal when a point or an exponent follows
its digits (`scanDecimal`, #1028). -/
def scanNumber (line : Nat) (c : Char) (cs : List Char) : Except SyntaxError (Tok × List Char) := do
  let decimal (whole : Option Nat) (rest : List Char) :=
    (scanDecimal whole rest).mapError (SyntaxError.mk line)
  if c == '.' then
    match ← decimal none (c :: cs) with
    | some (d, rest) => return (.float d, rest)
    | none => return (.sym ".", cs)
  let (value, rest) ← scanInteger line c cs
  match ← decimal (some value) rest with
  | some (d, rest) => return (.float d, rest)
  | none => return (.int value, rest)

/-- Read up to the given number of octal or hex digits. Return their
value, their count and the characters after them. -/
def escapeDigits (octal : Bool) (width : Nat) (cs : List Char) : Nat × Nat × List Char :=
  let ds := (cs.take width).takeWhile fun c =>
    if octal then c.isDigit && c < '8' else c.isHexDigit
  let base := if octal then 8 else 16
  let value := ds.foldl (fun n d => base * n + digitValue d) 0
  (value, ds.length, cs.drop ds.length)

/-- An escape after a backslash, other than a physical line break.
Numeric escapes denote Unicode scalars, including octal values above 255. -/
def stringEscape (opened line : Nat) (c : Char) (cs : List Char) :
    Except SyntaxError (Char × List Char) := do
  match c with
  | '\\' | '"' | '\'' => return (c, cs)
  | 'a' => return ('\x07', cs)
  | 'b' => return ('\x08', cs)
  | 'f' => return ('\x0c', cs)
  | 'n' => return ('\n', cs)
  | 'r' => return ('\r', cs)
  | 't' => return ('\t', cs)
  | 'v' => return ('\x0b', cs)
  | 'x' | 'u' | 'U' =>
    let (width, msg) := match c with
      | 'x' => (2, "invalid hex escape sequence: exactly two hex digits needed")
      | 'u' => (4, "invalid unicode escape sequence: \\u requires exactly four hex digits")
      | _ => (8, "invalid unicode escape sequence: \\U requires exactly eight hex digits")
    let (n, count, rest) := escapeDigits false width cs
    if count != width then throw ⟨if c == 'x' then opened else line, msg⟩
    if n > 0x10ffff then
      throw ⟨line, "unicode escape sequence out of range: value must not exceed U+10FFFF"⟩
    if 0xd800 ≤ n && n ≤ 0xdfff then
      throw ⟨line, "unicode escape sequences do not support surrogate code points " ++
        "(U+D800 to U+DFFF); use '\\U' with the full code point (not a UTF-16 surrogate pair)"⟩
    return (Char.ofNat n, rest)
  | _ =>
    if c.isDigit && c < '8' then
      let (n, _, rest) := escapeDigits true 3 (c :: cs)
      return (Char.ofNat n, rest)
    throw ⟨line, "invalid escape sequence"⟩

/-- A string in progress. Its opening line and delimiter stay fixed.
The text so far includes any physical line breaks that belong to it.
The last bad escape is reported only if the string closes. -/
structure OpenString where
  opened : Nat
  quote : Char
  triple : Bool
  text : String := ""
  invalid : Option SyntaxError := none

/-- Read up to the matching unescaped delimiter. At a physical line
break a triple-quoted string gains a newline. A backslash at the break
continues either kind of string without adding the break. -/
def scanString (line : Nat) (s : OpenString) :
    Nat → List Char → Except SyntaxError (Sum OpenString (String × List Char))
  | _, [] =>
    if s.triple then pure (.inl { s with text := s.text.push '\n' })
    else throw ⟨s.opened, "unterminated string"⟩
  | 0, _ :: _ => throw ⟨line, "a line too long to read"⟩
  | _ + 1, ['\\'] | _ + 1, ['\\', '\r'] => pure (.inl s)
  | fuel + 1, '\\' :: c :: cs =>
    match stringEscape s.opened line c cs with
    | .ok (d, rest) => scanString line { s with text := s.text.push d } fuel rest
    | .error e => scanString line { s with invalid := some e } fuel cs
  | fuel + 1, c :: cs =>
    if c == s.quote && (!s.triple || cs.take 2 == [c, c]) then
      match s.invalid with
      | some e => throw e
      | none => pure (.inr (s.text, if s.triple then cs.drop 2 else cs))
    else if !s.triple && c == '\r' then throw ⟨s.opened, "unterminated string"⟩
    else scanString line { s with text := s.text.push c } fuel cs

/-- The words that the grammar reads as more than a name, in some place. -/
def grammarWords : List String :=
  Core.Name.keywords ++
  ["assert", "async", "await", "class", "comptime", "deinit", "del", "except", "finally", "for",
   "from", "global", "imm", "import", "in", "is", "lambda", "match", "mut", "None", "nonlocal", "out",
   "raise", "raises", "read", "thin", "trait", "try", "with", "yield", "_"]

/-- The name written `w` between backticks, which is a name whatever `w` is:
`w` itself, or, when `w` alone would not be one, `w` in its backticks. -/
def quotedName (w : String) : Core.Name :=
  if Core.Name.isIdentifier w && !grammarWords.contains w then w else "`" ++ w ++ "`"

/-- The tokens completed on one physical line, the resulting bracket
depth and any string still open. A string token keeps its opening line.
Each step consumes characters or finishes the line. -/
def lexChars (line : Nat) : Nat → List Char → Nat → Option OpenString →
    Except SyntaxError (List Token × Nat × Option OpenString)
  | _, [], depth, none => pure ([], depth, none)
  | 0, _, _, _ => throw ⟨line, "a line too long to read"⟩
  | fuel + 1, cs, depth, some s => do
    match ← scanString line s fuel cs with
    | .inl pending => pure ([], depth, some pending)
    | .inr (text, rest) =>
      let (toks, d, pending) ← lexChars line fuel rest depth none
      pure (⟨.str text, s.opened⟩ :: toks, d, pending)
  | fuel + 1, '.' :: '.' :: '.' :: rest, depth, none => do
    -- Keep the three symbols used by bareLine. The last dot of an
    -- ellipsis cannot start a fraction with the next digit.
    let (toks, d, pending) ← lexChars line fuel rest depth none
    let dot : Token := ⟨.sym ".", line⟩
    pure (dot :: dot :: dot :: toks, d, pending)
  | fuel + 1, c :: cs, depth, none =>
    let next (t : Tok) (rest : List Char) (depth' : Nat) := do
      let (toks, d, pending) ← lexChars line fuel rest depth' none
      pure (⟨t, line⟩ :: toks, d, pending)
    if c == ' ' || c == '\t' || c == '\r' then lexChars line fuel cs depth none
    else if c == '#' then pure ([], depth, none)
    else if c.isDigit || c == '.' && cs.head?.any Char.isDigit then do
      let (t, rest) ← scanNumber line c cs
      next t rest depth
    else if isNameStart c then
      let name := (c :: cs).takeWhile isNameChar
      next (.ident (String.ofList name)) ((c :: cs).dropWhile isNameChar) depth
    else if c == '`' then
      let name := cs.takeWhile (· != '`')
      let rest := cs.dropWhile (· != '`')
      if rest.isEmpty then throw ⟨line, "unterminated backtick identifier"⟩
      else if name.isEmpty then throw ⟨line, "backtick identifier must not be empty"⟩
      else if !name.all isNameChar then
        throw ⟨line, "a name in backticks with other characters than letters, digits and `_`"⟩
      else next (.ident (quotedName (String.ofList name))) rest.tail depth
    else if c == '"' || c == '\'' then
      let triple := cs.take 2 == [c, c]
      lexChars line fuel (if triple then cs.drop 2 else cs) depth
        (some { opened := line, quote := c, triple })
    else
      match symbols.find? fun s => (c :: cs).take s.length == s.toList with
      | some s =>
        let depth' :=
          if s == "(" || s == "[" then depth + 1
          else if s == ")" || s == "]" then depth - 1
          else depth
        next (.sym s) ((c :: cs).drop s.length) depth'
      | none => throw ⟨line, s!"unexpected character {c}"⟩

/-- The words after which an expression is still to come, so that a `(` or a
`[` after one opens a group or a list. `type_of` and `comptime` read what is
in their parentheses as a group. -/
def wordsBeforeOperand : List String :=
  ["in", "not", "and", "or", "is", "if", "elif", "else", "while", "for", "return", "raise", "assert", "with",
   "var", "ref", "comptime", "type_of"]

/-- Whether an expression can end in the token `t`. -/
def endsOperand : Tok → Bool
  | .ident x => !wordsBeforeOperand.contains x
  | .int _ | .float _ | .str _ => true
  | .sym s => [")", "]", "^"].contains s
  | _ => false

/-- Whether the token `t` can carry on an expression that is complete
without it, as an infix operator does, or a string after a string. -/
def carriesOn : Tok → Bool
  | .ident x => ["if", "and", "or", "in", "is", "not"].contains x
  | .sym s => !([")", "]", ",", ":", ";", "->", "~"].contains s)
  | .str _ => true
  | _ => false

/-- The tokens `ts` without the line breaks in brackets that end nothing.
Such a break is a `newline` that stands before a line in brackets that is no
deeper than its statement. It stays, and is an error, where the line carries
on an expression that is complete, or gives an element after a comma, in
the brackets of groups and lists alone. `groups` says of each open bracket,
from the innermost, whether it is one of these, and `last` is the token
before. -/
def settleBreaks (groups : List Bool) (last : Tok) : List Token → List Token
  | [] => []
  | t :: rest =>
    match t.tok with
    | .sym s =>
      let groups := if ["(", "[", "{"].contains s then (s != "{" && !endsOperand last) :: groups
        else if [")", "]", "}"].contains s then groups.drop 1 else groups
      t :: settleBreaks groups t.tok rest
    | .newline =>
      let next := (rest.head?.map (·.tok)).getD .newline
      let stops := groups.all id &&
        (endsOperand last && carriesOn next || last == .sym "," && next != .sym ")" && next != .sym "]")
      if groups.isEmpty || rest.isEmpty || stops then t :: settleBreaks groups t.tok rest else settleBreaks groups last rest
    | u => t :: settleBreaks groups u rest

/-- One step per character, plus one to handle an open string even
when no characters remain. -/
def lexLine (line : Nat) (cs : List Char) (depth : Nat) (pending : Option OpenString) :
    Except SyntaxError (List Token × Nat × Option OpenString) :=
  lexChars line (cs.length + 1) cs depth pending

/-- The indentation of a line: its leading spaces. -/
def indentation (cs : List Char) : Nat := (cs.takeWhile (· == ' ')).length

/-- Whether a line is blank or holds only a comment. -/
def isBlank (cs : List Char) : Bool :=
  match cs.dropWhile (fun c => c == ' ' || c == '\t' || c == '\r') with
  | [] => true
  | c :: _ => c == '#'

/-- The tokens that end a file at the line `n`, given the stack of
enclosing indentations. -/
def closeFile (n : Nat) (stack : List Nat) : List Token :=
  (stack.dropLast.map fun _ => ⟨.dedent, n⟩) ++ [⟨.newline, n⟩]

/-- Keep the layout and tokens of lines joined by an open string until it
closes. A text error discards that group. A bad dedent records a layout
error and opens a block at the new indentation so scanning can continue. -/
def lexLines : List String → Nat → List Nat → Nat →
    Option (OpenString × List Token × List Nat × Option SyntaxError) → Lexed
  | [], n, stack, _, pending =>
    { tokens := closeFile n stack
      fileError := pending.map fun p => ⟨p.1.opened, "unterminated string"⟩ }
  | l :: ls, n, stack, depth, pending =>
    let cs := l.toList
    if pending.isNone && isBlank cs then lexLines ls (n + 1) stack depth none else
    let (held, chars, stack', misindent) : List Token × List Char × List Nat × Option SyntaxError :=
      match pending with
      | some (_, held, nextStack, err) => (held, cs, nextStack, err)
      | none =>
        let col := indentation cs
        if depth > 0 then (if col ≤ stack.headD 0 then [⟨.newline, n⟩] else [], cs, stack, none) else
        match cs.drop col with
        | ';' :: rest => ([⟨.lineSemi col, n⟩], rest, stack, none)
        | _ =>
          let top := stack.headD 0
          if col > top then ([⟨.indent col, n⟩], cs, col :: stack, none)
          else if col == top then ([], cs, stack, none)
          else
            let dedents : List Token := (stack.takeWhile (· > col)).map fun _ => ⟨.dedent, n⟩
            let rest := stack.dropWhile (· > col)
            if rest.headD 0 == col then (dedents, cs, rest, none)
            else (dedents ++ [⟨.indent col, n⟩], cs, col :: rest,
              some ⟨n, "a dedent to no enclosing indentation"⟩)
    match lexLine n chars depth (pending.map Prod.fst) with
    | .error e => { tokens := closeFile n stack, fileError := some e }
    | .ok (toks, d, some s) =>
      lexLines ls (n + 1) stack d (some (s, held ++ toks, stack', misindent))
    | .ok (toks, d, none) =>
      let nl : List Token := if d > 0 then [] else [⟨.newline, n⟩]
      let after := lexLines ls (n + 1) stack' d none
      { after with
        tokens := held ++ toks ++ nl ++ after.tokens
        layoutError := misindent <|> after.layoutError }

/-- The tokens of a `.mojo` file, with its errors. -/
def lexAll (source : String) : Lexed :=
  let lexed := lexLines (source.splitOn "\n") 1 [0] 0 none
  { lexed with tokens := settleBreaks [] .newline lexed.tokens }

/-- The tokens of a `.mojo` file that has no error in its text or its
layout. -/
def lex (source : String) : Except SyntaxError (List Token) :=
  let lexed := lexAll source
  match lexed.fileError <|> lexed.layoutError with
  | some e => throw e
  | none => pure lexed.tokens

end MojoGrimoire.Parse
