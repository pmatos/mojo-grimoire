import MojoGrimoire.Parse.Block
import MojoGrimoire.Parse.ImportForms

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
    | [.sym "..."] => true
    | _ => false

/-- The error of the declaration's name that starts `ts`, after a word on the
line `line`, if it has none that can be bound. -/
def nameError (line : Nat) (ts : List Token) : Option SyntaxError :=
  match nonDiscardName.run { toks := ts, last := line, lines := [], bodies := [] } with
  | .ok _ => none
  | .error e => some e

/-- The error of what stands after a part of a line at file scope, before the
tokens `ts`: a `;` or the end of the line does, and no deeper line. -/
def partEnd (ts : List Token) : Option SyntaxError :=
  match ts with
  | ⟨.newline, _⟩ :: ⟨.indent _, l⟩ :: _ => some ⟨l, "expected a struct or a function"⟩
  | t :: _ => if t.tok == .newline || t.tok == .sym ";" then none else some ⟨t.line, "expected the end of the line"⟩
  | [] => none

/-- The error of the import that starts `ts`, or of what stands after it. -/
def importLineError (ts : List Token) : Option SyntaxError :=
  match (importForm ts.length).run { toks := ts, lines := [], bodies := [] } with
  | .error e => some e
  | .ok (_, st) => partEnd st.toks

/-- The error of the constant whose `comptime` stands on the line `line`
before `ts`: its name must stand on that line, and more must follow it. -/
def constantError (line : Nat) (ts : List Token) : Option SyntaxError :=
  match nameError line ts, (ts.drop 1).head? with
  | some e, _ => some e
  | none, some t => if [.sym "[", .sym ":", .sym "=", .sym ","].contains t.tok then none
      else some ⟨line, "expected '=' in a comptime declaration"⟩
  | none, none => none

/-- The words that start a statement which file scope refuses before it is
read. -/
def refusedKeywords : List String :=
  compoundKeywords ++ ["elif", "else", "except", "finally", "case", "guard", "enum", "union", "comptime", "lambda",
    "yield", "del", "global", "nonlocal", "and", "or", "in", "is", "as"]

/-- The error of the statement that starts with `t`, before the tokens `ts`,
at file scope, where none may stand: its own, or else that it stands there. -/
def statementError (t : Token) (ts : List Token) : SyntaxError :=
  let scope : SyntaxError := ⟨t.line, "expected a struct or a function"⟩
  if refusedKeywords.any (t.tok == .ident ·) then scope else
  match (simpleStmt (10 * ts.length + 100)).run { toks := t :: ts, lines := [], bodies := [] } with
  | .ok _ => scope
  | .error e => e

/-- The first error of the line at file scope that starts with `t`, before
the tokens `ts`, or of a part of it after a `;`, if it is one that precedes
the errors of the signatures and of the bodies. `first` tells the first part
of a line, and `decorated` a line after a decorator, which declares
something. -/
def fileLineError (t : Token) (ts : List Token) (first decorated : Bool) : Option SyntaxError :=
  let error : Option SyntaxError := some ⟨t.line, "expected a struct or a function"⟩
  let after := ts.head?.map (·.tok)
  match t.tok with
  | .ident "def" | .ident "struct" | .ident "trait" | .ident "enum" | .ident "union" =>
    if first then nameError t.line ts else error
  | .ident "fn" | .ident "__extension" | .ident "__enum" | .sym "@" => none
  | .ident "from" | .ident "import" => if decorated then error else importLineError (t :: ts)
  | .ident "async" => if after == some (.ident "def") then nameError t.line (ts.drop 1) else error
  | .ident "comptime" =>
    if [some (.ident "if"), some (.ident "for"), some (.ident "while"),
        some (.ident "assert")].contains after then error else constantError t.line ts
  | .ident "pass" | .ident "break" | .ident "continue" | .sym "..." => partEnd ts
  | _ => if decorated then error else some (statementError t ts)

/-- Where `walkLines` is: the number of blocks open; whether a part of a line
starts, and whether it is the first of its line; whether the line before is a
decorator; and whether the line may hold several parts, and declares
something that a docstring may follow, or is that docstring, after which a `;`
may start a line. -/
structure LineWalk where
  depth : Nat := 0
  start : Bool := true
  first : Bool := true
  decorator : Bool := false
  parts : Bool := false
  constant : Bool := false
  docstring : Bool := false

/-- The first error that `error` finds of the lines of a file or of a type's
body, whose tokens start with `ts`, outside the blocks in them. It takes the
first token of a line, or of a part of one after a `;`, and the tokens after
it, with whether it is the first part and whether a decorator stands before
it. A string literal alone on the line after a constant or a field is its
docstring. `body` holds for a type's body, which its last dedent ends. -/
def walkLines (error : Token → List Token → Bool → Bool → Option SyntaxError) (body : Bool) (w : LineWalk) :
    List Token → Option SyntaxError
  | [] => none
  | t :: ts => match t.tok with
    | .indent _ => walkLines error body { w with depth := w.depth + 1, constant := false } ts
    | .dedent => if body && w.depth == 0 then none else walkLines error body { w with depth := w.depth - 1 } ts
    | .newline => walkLines error body { w with start := true, first := true } ts
    | .sym ";" => if w.start && w.first && w.depth == 0 && !w.docstring then some ⟨t.line, "expected an expression"⟩ else
        walkLines error body { w with start := w.depth == 0 && w.parts, first := false, constant := false, docstring := false } ts
    | u =>
      if !w.start || w.depth != 0 then walkLines error body { w with start := false } ts
      else if (u matches .str _) && w.constant && ts.head?.map (·.tok) == some .newline then
        walkLines error body { w with start := false, constant := false, docstring := true } ts
      else match error t ts w.first w.decorator with
        | some e => some e
        | none =>
          let inline := ((ts.takeWhile (·.tok != .newline)).getLast?.map (·.tok)) != some (.sym ":")
          walkLines error body
            { start := false, decorator := u == .sym "@"
              constant := u == .ident "comptime" || u == .ident "var" || body && u == .ident "case" || u == .ident "struct" && inline
              parts := ![.sym "@", .ident "def", .ident "struct", .ident "trait", .ident "enum", .ident "union", .ident "async"].contains u } ts

/-- The tokens of a file after its docstring: a string literal alone on the
first line. -/
def afterModuleDocstring : List Token → List Token
  | ⟨.str _, _⟩ :: ⟨.newline, _⟩ :: ts => ts
  | ts => ts

/-- The first error at file scope of the file of the tokens `ts`, if any: an
indented first line, or the error of the first line outside every block that
has one (`fileLineError`). A string literal alone on the first line is
skipped, as the module's docstring. -/
def fileScopeError (ts : List Token) : Option SyntaxError :=
  match ts with
  | ⟨.indent _, l⟩ :: _ => some ⟨l, "expected a struct or a function"⟩
  | _ => walkLines fileLineError false {} (afterModuleDocstring ts)

/-- The error of the member of a struct or a trait that starts with `t`,
before the tokens `ts`, if it is one that precedes the errors of the types and
of the methods: that of its name, or of what is no member. Only an `enum` or
a `union` has cases, as `cases` says (#1810). -/
def memberLineError (cases : Bool) (t : Token) (ts : List Token) (first _decorated : Bool) : Option SyntaxError :=
  match t.tok with
  | .ident "def" =>
    if !first then some ⟨t.line, "'def' statement must be on its own line"⟩ else
    match memberName.run { toks := ts, last := t.line, lines := [], bodies := [] } with
    | .ok _ => none
    | .error e => some e
  | .ident "var" => nameError t.line ts
  | .ident "case" => if cases then nameError t.line ts else some ⟨t.line, "expected a field or a method"⟩
  | .ident "comptime" => constantError t.line ts
  | .ident "pass" | .sym "..." => partEnd ts
  | .ident "fn" | .sym "@" => none
  | _ => some ⟨t.line, "bare expressions must not appear within structs"⟩

/-- Fails with the first error of the members of a struct or a trait, which
are read from their first line, or on the line of its `:` when `inline` holds,
before the types and the methods (`memberLineError`). -/
def checkMembers (inline : Bool) : P Unit := do
  let ts := (← get).toks
  let ts := if inline then ts.takeWhile (·.tok != .newline) ++ [⟨.newline, 0⟩] else ts
  if let some e := walkLines (memberLineError (← get).caseType.isSome) true {} ts then throw e

/-- The error of a file that precedes every error of its declarations, if
any: the earlier of the error in its text and the first error at file scope,
the former when both are on one line. -/
def firstFileError (lexed : Lexed) : Option SyntaxError :=
  match lexed.fileError, fileScopeError lexed.tokens with
  | some text, some scope => some (if scope.line < text.line then scope else text)
  | text, scope => text <|> scope

end MojoGrimoire.Parse
