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
before `ts`: its name must stand on that line, and more must follow it. The file may
have a pattern there, `(a, b)` or `_`, but no struct. -/
def constantError (line : Nat) (ts : List Token) (file : Bool := false) : Option SyntaxError :=
  if file && [some (.sym "("), some (.ident "_")].contains (ts.head?.map (·.tok)) then none else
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

/-- The tokens `ts` up to a `:` that ends its line after a `)`. -/
def beforeLastColon : List Token → List Token
  | p :: t :: u :: ts =>
    if p.tok == .sym ")" && t.tok == .sym ":" && t.line < u.line then [p, ⟨.newline, t.line⟩]
    else p :: beforeLastColon (t :: u :: ts)
  | ts => ts

/-- The error of the statement that starts with `t`, before the tokens `ts`,
at file scope, where none may stand: its own, or else that it stands there. A
`:` at the end of its line is not reached after a `)`. -/
def statementError (t : Token) (ts : List Token) : SyntaxError :=
  let scope : SyntaxError := ⟨t.line, "expected a struct or a function"⟩
  if refusedKeywords.any (t.tok == .ident ·) then scope else
  match (simpleStmt (10 * ts.length + 100)).run { toks := beforeLastColon (t :: ts), lines := [], bodies := [] } with
  | .ok _ => scope
  | .error e => e

/-- The error of a `raise` on the line `line` where no function is around it, before
the tokens `ts`: that of the expression after it, or else that nothing takes what it raises.
What follows the expression is not reached. -/
def raiseError (line : Nat) (ts : List Token) : SyntaxError :=
  if ts.head?.all (·.tok == .newline) then ⟨line, raiseOutside⟩ else
  match (expr (10 * ts.length + 100)).run { toks := ts, lines := [], bodies := [] } with
  | .ok _ => ⟨line, raiseOutside⟩
  | .error e => e

/-- The words that start a statement or a declaration also after a decorator on
its line. -/
def decoratedKeywords : List String :=
  ["def", "struct", "comptime", "import", "from", "var", "for", "while", "if", "return", "raise", "pass", "try",
    "with", "break", "continue", "async", "fn", "match", "enum", "union", "trait"]

/-- Whether what follows a decorator on its line `line`, with the tokens `ts`,
holds something that starts a statement, outside `depth` brackets. -/
def besideDecorator (line depth : Nat) : List Token → Bool
  | [] => false
  | t :: ts => match t.tok with
    | .sym "(" | .sym "[" | .sym "{" => besideDecorator line (depth + 1) ts
    | .sym ")" | .sym "]" | .sym "}" => besideDecorator line (depth - 1) ts
    | u => t.line == line && u != .newline &&
        ((depth == 0 && decoratedKeywords.any (u == .ident ·)) || besideDecorator line depth ts)

/-- What follows the list in brackets whose opening one stands before `ts`, inside `depth` more. -/
def afterList (depth : Nat) : List Token → List Token
  | [] => []
  | t :: ts => match t.tok with
    | .sym "(" | .sym "[" | .sym "{" => afterList (depth + 1) ts
    | .sym ")" | .sym "]" | .sym "}" => if depth == 0 then ts else afterList (depth - 1) ts
    | _ => afterList depth ts

/-- The error of the name or of the missing `:` of the extension whose `__extension` stands on the
line `line` before `ts` (#2503). -/
def extensionError (line : Nat) (ts : List Token) : Option SyntaxError :=
  if let some e := nameError line ts then some e else
  let lists := ["[", "("].foldl (init := ts.drop 1) fun rest opening => match rest with
    | t :: more => if t.tok == .sym opening then afterList 0 more else rest
    | [] => []
  -- The name before a `.` is looked up first, and is that of no struct.
  if lists.head?.any fun t => t.tok == .sym ":" || t.tok == .sym "." then none else
    some ⟨(lists.head?.map (·.line)).getD line, "expected ':' in extension definition"⟩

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
  | .ident "__extension" => if first then extensionError t.line ts else error
  | .ident "fn" | .ident "__enum" => none
  | .sym "@" => if besideDecorator t.line 0 ts then some ⟨t.line, "a decorator stands on a line of its own"⟩ else none
  | .ident "from" | .ident "import" => if decorated then error else importLineError (t :: ts)
  | .ident "async" => if after == some (.ident "def") then nameError t.line (ts.drop 1) else error
  | .ident "comptime" =>
    if [some (.ident "if"), some (.ident "for"), some (.ident "while"),
        some (.ident "assert"), some (.ident "match"), some (.ident "guard")].contains after then error else constantError t.line ts true
  | .ident "pass" | .ident "break" | .ident "continue" | .sym "..." => partEnd ts
  | .ident "raise" => if decorated then error else some (raiseError t.line ts)
  | _ => if decorated then error else some (statementError t ts)

/-- Where `walkLines` is: the number of blocks open; whether a part of a line
starts, and whether it is the first of its line; the line of the decorator that
is the line before, if it is one; and whether the line may hold several parts, and declares
something that a docstring may follow, or is that docstring, after which a `;`
may start a line. -/
structure LineWalk where
  depth : Nat := 0
  start : Bool := true
  first : Bool := true
  decorator : Option Nat := none
  whole : Bool := false
  parts : Bool := false
  constant : Bool := false
  docstring : Bool := false

/-- The first error that `error` finds of the lines of a file or of a type's
body, whose tokens start with `ts`, outside the blocks in them. It takes the
first token of a line, or of a part of one after a `;`, and the tokens after
it, with whether it is the first part and whether a decorator stands before
it. What follows a decorator stands at its column, or it is the error. A string
literal alone on the line after a constant or a field is its docstring. `body` holds for a type's body, which its last dedent ends. In a file, whose first line may be indented, a
line left of that one is an error. -/
def walkLines (error : Token → List Token → Bool → Bool → Option SyntaxError) (body : Bool) (w : LineWalk) :
    List Token → Option SyntaxError
  | [] => none
  | t :: ts => match t.tok with
    | .indent _ =>
      if w.decorator.isSome && w.whole then some ⟨t.line, "expected a declaration after a decorator"⟩ else
      walkLines error body { w with depth := w.depth + 1, constant := false } ts
    | .dedent =>
      if let (some line, true) := (w.decorator, w.whole) then some ⟨line, "expected a declaration after a decorator"⟩ else
      if w.depth == 0 then
        if body then none else some ⟨t.line, "statement indentation must match the rest of the file"⟩
      else walkLines error body { w with depth := w.depth - 1 } ts
    | .newline => walkLines error body { w with start := true, first := true } ts
    | .sym ";" => if w.start && w.first && w.depth == 0 && !w.docstring then some ⟨t.line, "expected an expression"⟩ else
        walkLines error body { w with start := w.depth == 0 && w.parts, first := false, constant := false, docstring := false } ts
    | u =>
      if !w.start || w.depth != 0 then walkLines error body { w with start := false } ts
      else if (u matches .str _) && w.constant && ts.head?.map (·.tok) == some .newline then
        walkLines error body { w with start := false, constant := false, docstring := true } ts
      else match error t ts w.first w.decorator.isSome with
        | some e => some e
        | none =>
          let inline := ((ts.takeWhile (·.tok != .newline)).getLast?.map (·.tok)) != some (.sym ":")
          walkLines error body
            { start := false, decorator := if u == .sym "@" then some t.line else none
              whole := (nameError t.line ts).isNone && (ts[1]?.any fun t => t.tok == .newline || t.tok == .sym "(")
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
def memberLineError (cases : Bool) (t : Token) (ts : List Token) (first decorated : Bool) : Option SyntaxError :=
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
  | .ident "raise" => some (if decorated then ⟨t.line, "expected a declaration after a decorator"⟩ else raiseError t.line ts)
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
