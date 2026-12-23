import MojoGrimoire.Parse.Parser

/-!
The first error at file scope.

The compiler reports a line at file scope that starts no declaration, and a
declaration with no bindable name, before any syntax error of a
declaration's signature or of a body, even one earlier in the file (#1035).
`fileScopeError` reads the tokens of the whole file for such a line, and
`firstFileError` puts it in order with the error in the text of the file,
before any declaration is parsed. A line that starts a declaration that the model
does not read, such as a `comptime` constant, is left to `decls`, which
reports it in the order of the file.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether the logical line that starts `ts` holds only `pass`, `break`,
`continue` or `...`, with `;` between them or after them. -/
def bareLine (ts : List Token) : Bool :=
  let line := (ts.takeWhile (·.tok != .newline)).map (·.tok)
  let parts := line.splitOn (.sym ";")
  let parts := if parts.getLast? == some [] then parts.dropLast else parts
  parts.all fun (part : List Tok) => match part with
    | [.ident "pass"] | [.ident "break"] | [.ident "continue"] => true
    | [.sym ".", .sym ".", .sym "."] => true
    | _ => false

/-- The error of the declaration's name that starts `ts`, if it has none
that can be bound. -/
def nameError (ts : List Token) : Option SyntaxError :=
  match nonDiscardName.run { toks := ts, lines := [], bodies := [] } with
  | .ok _ => none
  | .error e => some e

/-- The error of an indented line right after the logical line that starts
`ts`, which opens no block. -/
def indentedNext (ts : List Token) : Option SyntaxError :=
  match ts.dropWhile (·.tok != .newline) with
  | _ :: t :: _ => match t.tok with
    | .indent _ => some ⟨t.line, "expected a struct or a function"⟩
    | _ => none
  | _ => none

/-- The first error of the line at file scope that starts with `t`, before
the tokens `ts`, if it is one that precedes the errors of the signatures and
of the bodies. -/
def fileLineError (t : Token) (ts : List Token) : Option SyntaxError :=
  let error : Option SyntaxError := some ⟨t.line, "expected a struct or a function"⟩
  let after := ts.head?.map (·.tok)
  match t.tok with
  | .ident "def" | .ident "struct" | .ident "trait" | .ident "enum" | .ident "union" => nameError ts
  | .ident "fn" | .ident "__extension" | .ident "__enum" | .sym "@" => none
  | .ident "from" | .ident "import" => indentedNext (t :: ts)
  | .ident "async" => if after == some (.ident "def") then none else error
  | .ident "comptime" =>
    if [some (.ident "if"), some (.ident "for"), some (.ident "while"),
        some (.ident "assert")].contains after then error else none
  | .ident "pass" | .ident "break" | .ident "continue" | .sym "." =>
    if bareLine (t :: ts) then indentedNext (t :: ts) else error
  | _ => error

/-- The first error at file scope of the file of the tokens `ts`, if any: an
indented first line, or the error of the first line outside every block that
has one (`fileLineError`), a `;` that starts a line at column zero included.
A string literal alone on the first line is skipped, as the module's
docstring, and one alone on the line after a constant, as the constant's. -/
def fileScopeError (ts : List Token) : Option SyntaxError :=
  match ts with
  | [] => none
  | t :: rest => match t.tok, rest with
    | .indent _, _ => some ⟨t.line, "expected a struct or a function"⟩
    | .str _, n :: rest' => if n.tok == .newline then go 0 true false rest' else go 0 true false ts
    | _, _ => go 0 true false ts
where
  /-- Walks the tokens with the number of blocks open, whether a logical
  line starts, and whether the last one at file scope declares a constant. -/
  go (depth : Nat) (start constant : Bool) : List Token → Option SyntaxError
    | [] => none
    | t :: ts => match t.tok with
      | .indent _ => go (depth + 1) start constant ts
      | .dedent => go (depth - 1) start constant ts
      | .newline => go depth true constant ts
      | .lineSemi 0 => some ⟨t.line, "expected a struct or a function"⟩
      | .lineSemi _ => go depth false constant ts
      | .str _ =>
        if start && depth == 0 && !(constant && ts.head?.map (·.tok) == some .newline) then
          some ⟨t.line, "expected a struct or a function"⟩
        else go depth false (constant && depth != 0) ts
      | _ =>
        if start && depth == 0 then
          match fileLineError t ts with
          | some e => some e
          | none => go depth false (t.tok == .ident "comptime") ts
        else go depth false constant ts

/-- The error of a file that precedes every error of its declarations, if
any: the earlier of the error in its text and the first error at file scope,
the former when both are on one line. -/
def firstFileError (lexed : Lexed) : Option SyntaxError :=
  match lexed.fileError, fileScopeError lexed.tokens with
  | some text, some scope => some (if scope.line < text.line then scope else text)
  | text, scope => text <|> scope

end MojoGrimoire.Parse
