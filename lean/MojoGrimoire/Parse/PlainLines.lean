import MojoGrimoire.Parse.ImportDecorators
import MojoGrimoire.Parse.InlineMlir
import MojoGrimoire.Parse.Layout
import MojoGrimoire.Parse.OperatorPlaces

/-!
Lines that mean nothing, or the same as others, once the layout is known
(#1600). They are rewritten in the tokens, before anything reads these.

- The decorators before a `pass` or a `...` are not looked at.
- A text after the value of a constant, or alone on the line below it, is its
  docstring, and so is one below a field on the line of its struct's `:`.
- A `;` at file scope separates imports, constants and `pass`, as the end of
  a line does.
- `async` before a function that the program never names changes nothing,
  since only a call of it makes a coroutine.
-/

namespace MojoGrimoire.Parse

/-- The words that start a statement which a `;` can follow at file scope, and
which can follow one. -/
def separable : List Tok :=
  [.ident "import", .ident "from", .ident "comptime", .ident "pass", .sym "..."]

/-- What is known of a line between two tokens. -/
structure PlainLine where
  /-- How many tokens are left out from here. -/
  skip : Nat := 0
  /-- Whether the next token starts a statement, and whether it starts a
  line. -/
  start : Bool := true
  first : Bool := true
  /-- Whether the statement is a constant. -/
  constant : Bool := false
  /-- Whether a `;` ends a line here. -/
  separates : Bool := false
  /-- The number of open brackets and of open blocks. -/
  brackets : Nat := 0
  blocks : Nat := 0
  /-- The token before. -/
  last : Tok := .newline

/-- The number of tokens of the decorators that `ts` starts with, when a `pass`
or a `...` follows them. -/
def decoratorsBeforePass (ts : List Token) : Option Nat :=
  go ts true 0
where
  /-- `start` says whether a line starts here, and `n` counts the tokens
  before it. -/
  go : List Token → Bool → Nat → Option Nat
    | [], _, _ => none
    | t :: ts, true, n =>
      if t.tok == .sym "@" then go ts false (n + 1)
      else if t.tok == .ident "pass" || t.tok == .sym "..." then some n
      else none
    | t :: ts, false, n => go ts (t.tok == .newline) (n + 1)

/-- Whether the token `t` ends a value that a docstring can follow. A text
after a text goes on with it. -/
def endsConstant (t : Tok) : Bool := endsOperand t && !(t matches .str _)

/-- What becomes of the token `t` before the tokens `ts`, in a program whose
tokens are `all`: the tokens in its place, and what is known after it. -/
def PlainLine.step (all : List Token) (st : PlainLine) (t : Token) (ts : List Token) :
    List Token × PlainLine :=
  let next := ts.head?.map (·.tok)
  if st.skip > 0 then ([], { st with skip := st.skip - 1 }) else
  let lineStart : PlainLine := { blocks := st.blocks }
  match t.tok, ts with
  -- The docstring of a field on the line of its struct, which `layout` puts
  -- behind an `indent` that nothing closes.
  | .newline, ⟨.indent _, _⟩ :: ⟨.str _, _⟩ :: ⟨u, _⟩ :: _ =>
    if st.brackets != 0 || st.last == .sym ":" || !(u == .newline || u == .sym ";") then ([t], lineStart)
    else ([], { st with skip := 2 })
  | .newline, _ => ([t], if st.brackets == 0 then lineStart else { st with last := .newline })
  | .indent _, _ => ([t], { lineStart with blocks := st.blocks + 1 })
  | .dedent, _ => ([t], { lineStart with blocks := st.blocks - 1 })
  | .sym ";", _ =>
    if st.brackets != 0 then ([t], { st with last := t.tok })
    else if st.separates && next.any fun u => u == .newline || separable.contains u then
      ([⟨.newline, t.line⟩], { lineStart with first := false, separates := true })
    else ([t], { st with start := true, first := false, constant := false, separates := false })
  | .str _, _ =>
    if st.constant && st.brackets == 0 && endsConstant st.last && (next == some .newline || next == some (.sym ";")) then
      ([], st)
    else ([t], { st with start := false, first := false, last := t.tok })
  | u, _ =>
    if let some n := if st.start && u == .sym "@" then decoratorsBeforePass (t :: ts) else none then
      ([], { st with skip := n - 1 })
    else
      let constant := if st.start then headOf u next == .constant else st.constant
      let separates := if st.start then st.blocks == 0 && (st.first || st.separates) && separable.contains u &&
          (u != .ident "comptime" || constant) else st.separates
      let brackets := match u with
        | .sym s => if ["(", "[", "{"].contains s then st.brackets + 1
          else if [")", "]", "}"].contains s then st.brackets - 1 else st.brackets
        | _ => st.brackets
      let st := { st with start := false, first := false, constant, separates, brackets, last := u }
      match u, ts with
      | .ident "async", ⟨.ident "def", _⟩ :: ⟨.ident f, _⟩ :: _ =>
        (if f != "main" && all.countP (·.tok == .ident f) == 1 then [] else [t], { st with start := true })
      | _, _ => ([t], st)

/-- The tokens `ts` of `layout` with the lines that mean nothing left out. -/
def plainLines (ts : List Token) : List Token :=
  go {} [] ts
where
  /-- The tokens from a place where `st` is known, after those of `done`, the last one first. -/
  go (st : PlainLine) (done : List Token) : List Token → List Token
    | [] => done.reverse
    | t :: rest =>
      let (out, st) := st.step ts t rest
      go st (out.reverse ++ done) rest

/-- The tokens of a `.mojo` file, with the first error in its text or in a decorator before an
import (`withoutImportDecorators`). Each call `source_location()` has its place (`placeCalls`),
each function that asks for that of its own call has it too (`callerPlaces`, and `operatorPlaces`
for an operator), and so has each assert (`placeAsserts`). Inline MLIR is there as calls (`withInlineMlir`). -/
def lexAll (source : String) : Lexed :=
  let lexed := lexLines source
  let (ts, wrong) := withoutImportDecorators (plainLines (layout (source.toList.count '\n' + 1) lexed.tokens))
  let fileError := match wrong, lexed.fileError with
    | some e, some e' => some (if e'.line < e.line then e' else e)
    | e, e' => e <|> e'
  let (tokens, outside) := withInlineMlir (placeAsserts source (callerPlaces source (operatorPlaces source (placeCalls source ts))))
  { tokens, fileError := fileError <|> outside }

/-- The tokens of a `.mojo` file that has no error in its text. -/
def lex (source : String) : Except SyntaxError (List Token) :=
  let lexed := lexAll source
  match lexed.fileError with
  | some e => throw e
  | none => pure lexed.tokens

end MojoGrimoire.Parse
