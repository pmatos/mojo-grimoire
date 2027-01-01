import MojoGrimoire.Core.Types
import MojoGrimoire.Parse.Decimal

/-!
The lexer: from the text of a `.mojo` file to a list of tokens.

Mojo, like Python, marks blocks by indentation. The lexer gives the column
at which each line starts, as an `indent` before its first token, and the end
of the line, as a `newline`. `MojoGrimoire.Parse.layout` reads these to find
the statements and the blocks. A line that is empty or holds only a comment
does not count. A comment runs from `#` to the end of the line. A `\` at the
end of a line joins the next one to it, and so does a string that is open
there, which three quotes or a `\` allow (#939, #1009).

An error in the text of a file, such as a string with no closing quote,
comes before an earlier error of a declaration (#1035). It stops the tokens.
-/

namespace MojoGrimoire.Parse

/-- A token: a name or keyword, an integer literal, a float literal, a
string literal, a symbol, the end of a logical line, or a change of indentation, an `indent` with
the new indentation. -/
inductive Tok where
  | ident (name : String)
  | int (value : Nat)
  | float (value : Decimal)
  | str (value : String)
  | sym (s : String)
  | newline
  | indent (col : Nat)
  | dedent
  deriving DecidableEq, Repr

/-- A token and the line it starts on, counted from 1. -/
structure Token where
  tok : Tok
  line : Nat
  deriving DecidableEq, Repr

/-- The words that Mojo reserves beyond `Core.Name.keywords`: those of
other statements and expressions, and those it keeps for later. None of
them can name a variable, a parameter, a field, a function or a struct,
or stand where a type or a name is read (#929). `alias` is not among
them. -/
def reservedWords : List String :=
  ["as", "assert", "async", "await", "case", "class", "comptime", "del", "enum", "except",
   "finally", "for", "from", "global", "guard", "import", "in", "is", "lambda", "match", "nonlocal",
   "raise", "trait", "try", "union", "with", "yield", "__enum", "__extension", "__match",
   "__mlir_region"]

/-- The keywords, which are not names. -/
def keywords : List String := Core.Name.keywords ++ reservedWords

/-- The words that are a name only between backticks. The other words with a
meaning, such as `mut` and `raises`, have it by their place, and backticks
do not change it. -/
def reservedNames : List String :=
  keywords ++ ["None", "Self", "_", "guard", "enum", "union", "type_of", "origin_of", "conforms_to"]

/-- The name written `w` between backticks: `w` itself, or, when `w` alone
is no name, `w` with its backticks. Any characters may stand there. Those that names of the model
have a meaning for, such as `.`, are kept as others that no program needs (`Core.Name.hidden`). -/
def quotedName (w : String) : Core.Name :=
  if Core.Name.isIdentifier w && !reservedNames.contains w then w else "`" ++ w.map Core.Name.hidden ++ "`"

/-- The words of inline MLIR. -/
def mlirWords : List String := ["__mlir_type", "__mlir_attr", "__mlir_op"]

/-- Whether the tokens `toks` of a file, the last one first, end inside the brackets of `__mlir_type`,
`__mlir_attr` or `__mlir_op`, `depth` brackets deep, where a name between backticks is a text. -/
def insideMlir (depth : Nat) : List Token → Bool
  | t :: u :: ts =>
    match t.tok with
    | .sym "[" => if depth == 0 then mlirWords.any (u.tok == .ident ·) else insideMlir (depth - 1) (u :: ts)
    | .sym "(" | .sym "{" => depth != 0 && insideMlir (depth - 1) (u :: ts)
    | .sym "]" | .sym ")" | .sym "}" => insideMlir (depth + 1) (u :: ts)
    | _ => insideMlir depth (u :: ts)
  | _ => false

/-- An error in the text of a program, found by the lexer or the parser: its
line and what went wrong. -/
structure SyntaxError where
  line : Nat
  message : String
  deriving DecidableEq, Repr

/-- The message of a `raise` that stands outside every function. -/
def raiseOutside : String := "'raise' stands outside every function"

/-- What the lexer reads of a file: its tokens, and the error that stopped
them, if any. -/
structure Lexed where
  tokens : List Token
  fileError : Option SyntaxError := none

/-- The symbols, longest first, so that `->` is read before `-`. -/
def symbols : List String :=
  ["**=", "//=", "<<=", ">>=", "...", "->", "**", "//", "<<", ">>", "==", "!=", "<=", ">=", "+=", "-=",
   "*=", "/=", "%=", "&=", "|=", "^=", "@=", ":=", "(", ")", "[", "]", "{", "}", ",", ":", ";", ".", "=", "+", "-", "~",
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

/-- The symbols that a t-string starts and ends with, which no other text
gives (#1820). Between them are its first text and, for each hole, a `{`, the
tokens of the expression, a `}` and the text that follows. -/
def templateOpen : String := "t\""
@[inherit_doc templateOpen] def templateClose : String := "\"t"

/-- How a string is written: the line on which it opens, its quote, whether
three of them delimit it, whether it is raw, whether it is a t-string, and the
last bad escape in it. -/
structure OpenString where
  opened : Nat
  quote : Char
  triple : Bool
  raw : Bool := false
  template : Bool := false
  bad : Option SyntaxError := none

/-- Reads the string `s` after its opening quotes: its text, the characters
after it, and the line on which it ends. A triple-quoted string holds the
line feeds in it. A backslash at the end of a line continues either kind of
string without its line feed. In a raw one, a backslash and the character
after it stand for themselves. The last bad escape is reported only if the
string closes. In a t-string a brace written twice is one of its text, and a
single `{` starts a hole: the string that goes on after it is given too. An
unknown escape in a t-string is the character after the backslash. -/
def scanString : OpenString → Nat → Nat → List Char → String →
    Except SyntaxError (String × List Char × Nat × Option OpenString)
  | s, 0, _, _, _ | s, _, _, [], _ => throw ⟨s.opened, "unterminated string"⟩
  | s, fuel + 1, line, '\\' :: '\r' :: '\n' :: cs, text | s, fuel + 1, line, '\\' :: '\n' :: cs, text =>
    scanString s fuel (line + 1) cs (if s.raw then text ++ "\\\n" else text)
  | s, fuel + 1, line, '\\' :: c :: cs, text =>
    if s.raw then
      if s.template && (c == '{' || c == '}') then scanString s fuel line (c :: cs) (text.push '\\')
      else scanString s fuel line cs ((text.push '\\').push c)
    else
    match stringEscape s.opened line c cs with
    | .ok (d, rest) => scanString s fuel line rest (text.push d)
    | .error e =>
      if s.template && !"xuU{}".contains c then scanString s fuel line cs (text.push c)
      else scanString { s with bad := some e } fuel line cs text
  | s, fuel + 1, line, c :: cs, text =>
    if c == s.quote && (!s.triple || cs.take 2 == [c, c]) then
      match s.bad with
      | some e => throw e
      | none => pure (text, if s.triple then cs.drop 2 else cs, line, none)
    else if s.template && (c == '{' || c == '}') then
      if cs.head? == some c then scanString s fuel line (cs.drop 1) (text.push c)
      else if c == '{' then pure (text, cs, line, some s)
      else throw ⟨line, "a single '}' in a t-string"⟩
    else if !s.triple && (c == '\r' || c == '\n') then throw ⟨s.opened, "unterminated string"⟩
    else scanString s fuel (if c == '\n' then line + 1 else line) cs (text.push c)

/-- The string that the prefix `name` before the quote `quote` starts, if it
is one: a raw one for `r`, a t-string for `t`, and both for the two. -/
def prefixedString (opened : Nat) (name : String) (quote : Char) : Option OpenString :=
  let name := name.toLower
  if ["r", "t", "rt", "tr"].contains name then
    some { opened, quote, triple := false, raw := name != "t", template := name != "r" }
  else none

/-- Where the lexer is in the text: the line; the blanks read so far of a
line that has no token yet, the last first, or none after its first token;
the blanks before the last line that has a token; the line on which the last
token ends; the tokens, the last first; and the t-strings whose holes are
open, the innermost first, each with the number of braces open in the hole. -/
structure Spot where
  line : Nat := 1
  margin : Option (List Char) := some []
  before : List Char := []
  ended : Nat := 1
  tokens : List Token := []
  holes : List (OpenString × Nat) := []

/-- The spot after the token `t`, which ends on the line `ended`. The first
of a line has the end of the line before in front of it, and its column. -/
def Spot.push (p : Spot) (t : Tok) (ended : Nat := p.line) : Spot :=
  let tokens := match p.margin with
    | none => p.tokens
    | some blanks =>
      ⟨.indent blanks.length, p.line⟩ :: (if p.tokens.isEmpty then [] else ⟨.newline, p.ended⟩ :: p.tokens)
  { p with line := ended, margin := none, before := p.margin.getD p.before, ended, tokens := ⟨t, p.line⟩ :: tokens }

/-- The error of the blanks before the first token of a line: they mix tabs
and spaces when neither these nor those of the line before start the
other. A NUL is no blank. -/
def Spot.mixes (p : Spot) : Bool :=
  p.margin.any fun blanks =>
    let (a, b) := (blanks.filter (· != '\x00'), p.before.filter (· != '\x00'))
    !(a.isSuffixOf b || b.isSuffixOf a)

/-- The text after a `\` that ends its line, which blanks may follow. -/
def joinedLine (cs : List Char) : Option (List Char) :=
  match cs.dropWhile fun c => c == ' ' || c == '\t' || c == '\r' with
  | '\n' :: rest => some rest
  | _ => none

/-- The tokens of the text `cs` from the spot `p`, and the first error in
it, which ends them. A line that has a token starts with its column, an
`indent`, and ends with a `newline`; a `\` at its end joins the next line,
which then has neither. A form feed and a vertical tab start a line too, and
so does a carriage return. -/
def lexChars : Nat → List Char → Spot → Lexed
  | 0, _, p | _, [], p =>
    { tokens := (if p.tokens.isEmpty then [] else ⟨.newline, p.ended⟩ :: p.tokens).reverse }
  | fuel + 1, c :: cs, p =>
    let stop (e : SyntaxError) : Lexed := { lexChars 0 [] p with fileError := some e }
    let blank := { p with margin := p.margin.map (c :: ·) }
    if c == '\n' then lexChars fuel cs { p with line := p.line + 1, margin := some [] }
    else if c == '\r' then
      if cs.head? == some '\n' then lexChars fuel cs p
      else lexChars fuel cs { p with line := p.line + 1, margin := some [] }
    else if c == '\x0b' || c == '\x0c' then lexChars fuel cs { p with margin := some [] }
    else if c == ' ' || c == '\t' || c == '\x00' then lexChars fuel cs blank
    else if c == '#' then lexChars fuel (cs.dropWhile (· != '\n')) p
    else if c == '\\' then
      match joinedLine cs with
      | some rest => lexChars fuel rest { p with line := p.line + 1, margin := none }
      | none => stop ⟨p.line, "unexpected character \\"⟩
    else if p.mixes then stop ⟨p.line, "indentation must not mix tabs and spaces"⟩
    else
      let goOn (s : OpenString) (cs : List Char) (p : Spot) : Lexed :=
        match scanString s (cs.length + 1) p.line cs "" with
        | .ok (text, rest, ended, none) =>
          let p := p.push (.str text) ended
          lexChars fuel rest (if s.template then p.push (.sym templateClose) else p)
        | .ok (text, rest, ended, some s) =>
          lexChars fuel rest { (p.push (.str text) ended).push (.sym "{") with holes := (s, 0) :: p.holes }
        | .error e => stop e
      let openString (s : OpenString) (cs : List Char) : Lexed :=
        let triple := cs.take 2 == [s.quote, s.quote]
        goOn { s with triple } (if triple then cs.drop 2 else cs) (if s.template then p.push (.sym templateOpen) else p)
      if c.isDigit || c == '.' && cs.head?.any Char.isDigit then
        match scanNumber p.line c cs with
        | .ok (t, rest) => lexChars fuel rest (p.push t)
        | .error e => stop e
      else if isNameStart c then
        let name := String.ofList ((c :: cs).takeWhile isNameChar)
        let rest := (c :: cs).dropWhile isNameChar
        match (rest.head?.filter fun q => q == '"' || q == '\'').bind (prefixedString p.line name) with
        | some s => openString s (rest.drop 1)
        | none => lexChars fuel rest (p.push (.ident name))
      else if c == '`' then
        let name := cs.takeWhile fun d => d != '`' && d != '\n' && d != '\r'
        match cs.drop name.length with
        | '`' :: rest =>
          if insideMlir 0 p.tokens then lexChars fuel rest (p.push (.ident ("`" ++ (String.ofList name).map Core.Name.hidden ++ "`")))
          else if name.isEmpty then stop ⟨p.line, "backtick identifier must not be empty"⟩
          else lexChars fuel rest (p.push (.ident (quotedName (String.ofList name))))
        | _ => stop ⟨p.line, "unterminated backtick identifier"⟩
      else if c == '"' || c == '\'' then openString { opened := p.line, quote := c, triple := false } cs
      else
        match c, p.holes with
        | '}', (s, 0) :: holes => goOn s cs { p.push (.sym "}") with holes }
        | '}', (s, n + 1) :: holes => lexChars fuel cs { p.push (.sym "}") with holes := (s, n) :: holes }
        | '{', (s, n) :: holes => lexChars fuel cs { p.push (.sym "{") with holes := (s, n + 1) :: holes }
        | _, _ =>
        match symbols.find? fun s => (c :: cs).take s.length == s.toList with
        | some s => lexChars fuel ((c :: cs).drop s.length) (p.push (.sym s))
        | none => stop ⟨p.line, s!"unexpected character {c}"⟩

/-- The tokens of the lines of a file, each between its column and its end,
with the first error in the text. -/
def lexLines (source : String) : Lexed :=
  let cs := source.toList
  lexChars (cs.length + 1) cs {}

end MojoGrimoire.Parse
