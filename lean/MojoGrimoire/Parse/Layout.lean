import MojoGrimoire.Parse.CallPlaces

/-!
The layout: which lines go on with a statement, and which blocks they form
(#1600).

`lexLines` gives the tokens of each line of the text between the column at
which it starts, an `indent`, and its end, a `newline`. `layout` decides at
each line what it is.

A line goes on with the statement before it when something is still needed
there, as an operand is after an operator, even if it is no deeper. A line that
starts with what can go on with a statement that is complete, as an operator
or a `(` does, goes on with it when it is deeper than the first line of the
statement. Brackets change this only when they hold the arguments of a call,
the indices of a subscript, a signature or the elements of `{}`: any token
goes on in these. The brackets of a group and of a list do not.

Any other line starts a statement. After the `:` of a header it starts the
block of the header, whose column it sets, when it is deeper than the header.
A docstring sets no column: the line after it does. The statement on the line
of a header's `:` has no deeper line.
-/

namespace MojoGrimoire.Parse

/-- The words after which an expression is still to come, so that a `(` or a
`[` after one opens a group or a list. `type_of` and `comptime` read what is
in their parentheses as a group. -/
def wordsBeforeOperand : List String :=
  ["in", "not", "and", "or", "is", "if", "elif", "else", "while", "for", "return", "raise", "assert", "with",
   "var", "ref", "comptime", "type_of", "origin_of", "conforms_to", "match", "case", "guard", "await", "lambda"]

/-- Whether an expression can end in the token `t`. -/
def endsOperand : Tok → Bool
  | .ident x => !wordsBeforeOperand.contains x
  | .int _ | .float _ | .str _ => true
  | .sym s => [")", "]", "}", "^", "...", templateClose].contains s
  | _ => false

/-- Whether the token `t` can go on with an expression that is complete
without it, as an infix operator does. -/
def carriesOn : Tok → Bool
  | .ident x => ["if", "and", "or", "in", "is", "not", "raises", "where"].contains x
  | .sym s => !([")", "]", "}", "{", ";", "~", "@", "...", templateOpen].contains s)
  | _ => false

/-- Whether the string or the t-string that `t` starts joins the one that `last`
ends. -/
def joins (last t : Tok) : Bool :=
  (last matches .str _) && (t matches .str _) || last == .sym templateClose && t == .sym templateOpen

/-- The words that start a line at file scope. -/
def fileWords : List String := ["def", "fn", "async", "struct", "trait", "comptime", "import", "from", "pass"]

/-- Whether the token `t`, no infix operator, can start an operand: after a
`^` it makes this an exclusive or. -/
def startsTransferred : Tok → Bool
  | .ident _ | .int _ | .float _ | .str _ | .sym "~" | .sym "t\"" => true
  | _ => false

/-- What a statement is, as far as its lines depend on it: one with no block; a
constant; an import of modules or of the names of one, whose parts stand on one line; an `assert`, whose `,` and message
may stand on any line; the head of a block; or the head of a function or of a
type. -/
inductive Head where
  | plain
  | constant
  | imports
  | names
  | asserts
  | clause
  | function
  | type
  deriving DecidableEq, Repr

/-- The kind of the statement whose first word is `t` and whose second token
is `u`. -/
def headOf (t : Tok) (u : Option Tok) : Head :=
  match t, u with
  | .ident "comptime", some (.ident k) =>
    if ["if", "for", "while", "match", "guard"].contains k then .clause else if k == "assert" then .asserts else .constant
  | .ident "comptime", some (.sym "(") => .plain
  | .ident "comptime", _ => .constant
  | .ident k, _ =>
    if k == "import" then .imports
    else if k == "from" then .names
    else if k == "assert" then .asserts
    else if ["if", "elif", "else", "while", "for", "try", "except", "finally", "with", "match", "case", "guard"].contains k then .clause
    else if k == "def" || k == "fn" || k == "async" then .function
    else if ["struct", "trait", "enum", "union", "class", "__extension"].contains k then .type
    else .plain
  | _, _ => .plain

/-- An open bracket: of the arguments of a call, of a subscript, of a
signature or of `{}`, in which any token goes on; of a group; or of a
list. -/
inductive Bracket where
  | free
  | group
  | list
  deriving DecidableEq, Repr

/-- A block that is open: its column, the column of its header, whether it
holds the members of a type, and its `limit`, the column of the innermost
`if`, `try` or declaration around it, or of a branch of one. The compiler
finds where the block of one of these ends before it reads it, so a line that
goes on with a statement in it stands right of the limit. -/
structure OpenBlock where
  column : Nat
  header : Nat
  members : Bool := false
  limit : Option Nat := none

/-- What the layout knows between two tokens. -/
structure Layout where
  /-- The blocks that are open, the innermost first, and last the file. -/
  blocks : List OpenBlock := []
  /-- The column of the first line of the statement. -/
  column : Nat := 0
  /-- Whether the statement stands on the line of its header's `:`. -/
  oneLine : Bool := false
  /-- The column that a line which goes on with the statement stands right of
  (`OpenBlock.limit`), and whether the header sets that of its block. -/
  limit : Option Nat := none
  limits : Bool := false
  head : Head := .plain
  /-- Whether the header of a block still waits for its `:`. -/
  waits : Bool := false
  /-- The header whose `:` is the token before. -/
  opened : Option Head := none
  /-- Whether the next token starts a statement. -/
  start : Bool := true
  /-- Whether the statement is a field, a case or a constant. -/
  constant : Bool := false
  /-- Whether the statement stands on the line of a type's `:`. -/
  member : Bool := false
  /-- Whether the statement is a docstring, with which nothing goes on. -/
  docstring : Bool := false
  /-- The open brackets, the innermost first. -/
  brackets : List Bracket := []
  /-- The number of conditional expressions, and of `guard`s, that wait for
  their `else`. -/
  conditions : Nat := 0
  /-- Whether a `for` waits for its `in`. -/
  target : Bool := false
  /-- The token before, `.newline` where there is none, and the one before
  that. -/
  last : Tok := .newline
  earlier : Tok := .newline

/-- The words after which a declaration has its name, on the same line. -/
def Layout.names (st : Layout) : Bool :=
  match st.last with
  | .ident k => ["def", "struct", "enum", "union", "trait", "comptime", "async"].contains k ||
      (k == "var" || k == "case") && (st.member || st.blocks.head?.any (·.members))
  | _ => false

/-- Whether the token `next` opens the parameters or the brackets of the
declaration whose name is the token before, which must stand on its line. -/
def Layout.opensSignature (st : Layout) (next : Tok) : Bool :=
  match st.earlier with
  | .ident "def" => next == .sym "(" || next == .sym "["
  | .ident "struct" | .ident "trait" => next == .sym "["
  | _ => false

/-- The tokens after which something is needed, whatever the line it stands
on: an operator, `.`, `->`, a word that takes an operand, and the `:` of a
type. -/
def Layout.needs (st : Layout) (next : Tok) : Bool :=
  if st.head == .imports || st.head == .names then false else
  match st.last with
  | .ident k =>
    if k == "comptime" || k == "type_of" || k == "origin_of" || k == "conforms_to" then next == .sym "("
    else if k == "except" then next != .sym ":"
    else !["return", "raise", "try", "finally", "guard"].contains k && wordsBeforeOperand.contains k
  | .sym "." => true
  | .sym "," => st.head == .asserts
  | .sym ":" => st.opened.isNone
  | .sym s => !([")", "]", "}", "^", "=", ";", "@", "...", templateClose].contains s) && (s.length == 1 || !s.endsWith "=" ||
      ["==", "!=", "<=", ">=", ":="].contains s)
  | _ => false

/-- Whether the token `next` starts a line after a word that a name follows
on its own line, as something that is no name there: any word after `def`,
`enum`, `union` and the `case` of one, and
otherwise a word that is no value and, for a type and a field, no keyword. The
name is missing before anything else. -/
def Layout.misplacedName (st : Layout) (next : Tok) : Bool :=
  match st.last, next with
  | .ident k, .ident x =>
    if ["def", "async", "enum", "union", "case"].contains k then true
    else if k == "comptime" then !["True", "False", "None", "Self", "not", "if", "for", "while"].contains x
    else !(["None", "Self"] ++ keywords).contains x
  | _, .ident x => !(["None", "Self"] ++ keywords).contains x
  | _, _ => false

/-- The line of the error when the line `m`, which starts with `next`, does
not go on with the statement that ends on the line `n`: that of what may not
start a line, or that where something is missing. -/
def Layout.breakLine (st : Layout) (next : Tok) (m n : Nat) : Nat :=
  let own := st.needs next || st.last == .ident "except" || match st.head with
    | .names => [.ident "from", .ident "as", .sym "."].contains st.last || next == .sym "." ||
        [.ident "import", .sym ","].contains st.last && !fileWords.any (next == .ident ·)
    | .imports => [.ident "import", .ident "as", .sym ",", .sym "."].contains st.last || next == .sym "."
    | .function => next == .sym ":" || st.opensSignature next
    | .constant => st.last == .sym "=" || next == .sym "="
    | _ => st.opensSignature next
  if if st.names then st.misplacedName next else own then m else n

/-- Whether the line at the column `c` that starts with `next` goes on with
the statement, outside brackets. -/
def Layout.goesOn (st : Layout) (c : Nat) (next : Tok) : Bool :=
  if st.last == .newline || st.last == .sym ";" || st.opened.isSome || st.docstring then false
  else if next == .sym ";" then !((if st.oneLine then st.limit else st.blocks.head?.bind (·.limit)).any (c ≤ ·))
  else if st.limit.any (c ≤ ·) then false
  else if st.head == .imports || st.head == .names || st.last == .ident "except" && next == .sym ":" || st.opensSignature next ||
      st.names && next != .sym "(" then false
  else
    let deeper := c > st.column && !st.oneLine
    -- What is before the line is not complete, but may end there.
    let awaits := match st.last with
      | .ident k => k == "return" || k == "raise"
      | .sym s => s == "," || s.endsWith "="
      | _ => false
    st.needs next || deeper && awaits || match next with
      | .ident "else" => st.conditions > 0
      | .ident "in" => st.target || deeper
      | .ident "as" => st.head == .clause && st.waits
      | .sym ":" => deeper || (if st.waits then st.head == .clause else true)
      | .sym "," => deeper || st.head == .asserts
      | _ => deeper && (joins st.last next || carriesOn next || st.last == .sym "^" && startsTransferred next)

/-- Whether the line at the column `c` that starts with `next` goes on with
what is in the brackets of a group or a list. -/
def Layout.goesOnInGroup (st : Layout) (c : Nat) (next : Tok) : Bool :=
  c > st.column && !st.oneLine || st.needs next ||
    [.ident "else", .ident "for", .sym ",", .sym ":", .sym ")", .sym "]"].contains next ||
    !(st.last == .sym "," || endsOperand st.last && carriesOn next || st.last == .sym "^" && startsTransferred next ||
      joins st.last next)

/-- Whether the tokens `ts` start with a string alone on its line, and the
column of the line after it, if there is one. -/
def docstringLine : List Token → Option (Option Nat)
  | ⟨.str _, _⟩ :: ⟨.newline, _⟩ :: rest => match rest with
    | ⟨.indent c, _⟩ :: _ => some (some c)
    | _ => some none
  | _ => none

/-- The tokens that lead from the innermost block to a statement at the
column `c`, on the line `n`, and the blocks that are open then. A column
between two blocks opens two at once, which no rule reads. -/
def closeBlocks (c n : Nat) (blocks : List OpenBlock) : List Token × List OpenBlock :=
  let left := blocks.takeWhile fun b => b.column > c && b.header ≥ c
  let kept := blocks.drop left.length
  let out : List Token := left.map fun _ => ⟨.dedent, n⟩
  match kept with
  | [] => (out, [{ column := c, header := c }])
  | b :: _ => if b.column == c then (out, kept) else
      (out ++ [⟨.indent c, n⟩, ⟨.indent c, n⟩], { column := c, header := c } :: { column := c, header := c } :: kept)

/-- The start of a statement at the column `c` on the line `n`, whose tokens
are `ts`. -/
def Layout.newLine (st : Layout) (c n : Nat) (ts : List Token) : List Token × Layout :=
  let fresh (blocks : List OpenBlock) (c : Nat) : Layout :=
    { blocks, column := c, limit := (blocks.head?.map (·.limit)).getD none }
  let doc := docstringLine ts
  let top := (st.blocks.head?.map (·.column)).getD 0
  match st.opened with
  | some h =>
    if c > st.column then
      -- The line after a docstring sets the column of the block.
      let c := match (h == .function || h == .type), doc with
        | true, some (some d) => if d > st.column then d else c
        | _, _ => c
      let limit := if st.limits then some st.column else st.limit
      ([⟨.indent c, n⟩], { fresh (⟨c, st.column, h == .type, limit⟩ :: st.blocks) c with
        docstring := (h == .function || h == .type) && doc.isSome })
    else
      let (out, blocks) := closeBlocks c n st.blocks
      (out, fresh blocks c)
  | none =>
    if st.constant && doc.isSome && st.last != .sym ";" && (st.blocks.head?.any fun b => b.members && c > b.header && c ≤ b.column) then
      ([], { fresh st.blocks top with docstring := true })
    else if st.member && st.constant && doc.isSome && st.last != .sym ";" && c > st.column then
      ([], { fresh st.blocks st.column with oneLine := true, member := true, limit := st.limit })
    else
      let (out, blocks) := closeBlocks c n st.blocks
      (out, fresh blocks c)

/-- The layout after the token `t`, before the tokens `ts`. -/
def Layout.step (st : Layout) (t : Tok) (ts : List Token) : Layout :=
  let st := if st.opened.isSome then
      { st with opened := none, oneLine := true, start := true, member := st.opened == some .type
                limit := if st.limits then some st.column else st.limit } else st
  let next := ts.head?.map (·.tok)
  let started := st.start
  let st := if started then
      let h := headOf t next
      let limits := h == .function || h == .type || next == some (.ident "if") && t == .ident "comptime" ||
        [Tok.ident "if", .ident "elif", .ident "else", .ident "try", .ident "except"].contains t
      let whole := h == .function || h == .type || st.blocks.head?.any (·.members) ||
        h == .constant && st.blocks.length == 1
      { st with start := false, head := h, waits := [Head.clause, .function, .type].contains h, limits,
                limit := if whole && !st.oneLine then some st.column else st.limit
                constant := [Tok.ident "var", .ident "case", .ident "comptime"].contains t, conditions := if t == .ident "guard" || t == .ident "comptime" && next == some (.ident "guard") then 1 else 0,
                target := t == .ident "for" || t == .ident "comptime" && next == some (.ident "for") }
    else st
  let outside := st.brackets.isEmpty
  let bracket (s : String) : Bracket :=
    if s == "{" || endsOperand st.last then .free else if s == "(" then .group else .list
  let st := match t with
    | .sym ":" => if outside && st.waits then { st with waits := false, opened := some st.head } else st
    | .sym ";" => if outside then { st with start := true } else st
    | .sym s =>
      if ["(", "[", "{"].contains s then { st with brackets := bracket s :: st.brackets }
      else if [")", "]", "}"].contains s then { st with brackets := st.brackets.drop 1 } else st
    | .ident "if" => if outside && !started then { st with conditions := st.conditions + 1 } else st
    | .ident "else" => if outside && !started then { st with conditions := st.conditions - 1 } else st
    | .ident "in" => if outside then { st with target := false } else st
    -- The clauses of a comprehension go on as in the brackets of a call.
    | .ident "for" => if outside then st else { st with brackets := .free :: st.brackets.drop 1 }
    | _ => st
  { st with last := t, earlier := st.last }

/-- The end of a file whose last line is `last`, after a line that ends on
the line `n`: the ends of the statement, unless it needs more, and of the
blocks. -/
def Layout.close (st : Layout) (n last : Nat) : List Token :=
  (if st.needs .newline || !st.brackets.isEmpty then [] else [⟨.newline, n⟩]) ++
    (st.blocks.dropLast.map fun _ => ⟨.dedent, last⟩) ++ [⟨.newline, last⟩]

/-- The tokens `ts` of `lexLines` with the ends of the lines at which a
statement ends, and with the blocks as `indent` and `dedent`. A line in brackets that does not go on with
what they hold follows a `newline`, which no rule reads. In those of an import
neither a `,` nor an `as` nor the name after it starts a line. -/
def layoutLines (last : Nat) (st : Layout) : List Token → List Token
  | [] => [⟨.newline, last⟩]
  | [⟨.newline, n⟩] => st.close n last
  | ⟨.newline, n⟩ :: ⟨.indent c, m⟩ :: ts =>
    let next := (ts.head?.map (·.tok)).getD .newline
    if !st.brackets.isEmpty then
      if st.head == .names && ([Tok.sym ",", .ident "as"].contains next || st.last == .ident "as") then
        ⟨.newline, m⟩ :: layoutLines last st ts
      else if st.brackets.contains .free || st.goesOnInGroup c next then layoutLines last st ts
      else ⟨.newline, if st.brackets.head? == some .list then m else n⟩ :: layoutLines last st ts
    else if st.goesOn c next then layoutLines last st ts
    else
      let line := st.breakLine next m n
      let (out, st) := st.newLine c m ts
      ⟨.newline, line⟩ :: out ++ layoutLines last st ts
  | t :: ts =>
      let st' := st.step t.tok ts
      -- A docstring on the line of a header, with a block after it.
      match st.opened, docstringLine (t :: ts) with
      | some h, some (some d) =>
        if (h == .function || h == .type) && d > st.column then
          ⟨.newline, t.line⟩ :: ⟨.indent d, t.line⟩ :: t ::
            layoutLines last { blocks := ⟨d, st.column, h == .type, st.column⟩ :: st.blocks, column := d
                               start := false, docstring := true, last := t.tok } ts
        else t :: layoutLines last st' ts
      | _, _ => t :: layoutLines last st' ts

/-- The tokens `ts` of `lexLines` as statements and blocks (`layoutLines`),
for a file whose last line is `last`. The first line sets the column of the
file, or the one after it when it is the docstring. A `\\` cannot stand
before it. -/
def layout (last : Nat) : List Token → List Token
  | ⟨.indent c, _⟩ :: ts =>
    let c := match docstringLine ts with
      | some (some d) => d
      | _ => c
    layoutLines last { blocks := [{ column := c, header := c }], column := c, docstring := (docstringLine ts).isSome } ts
  | [] => [⟨.newline, last⟩]
  | t :: ts => ⟨.indent 0, t.line⟩ :: layoutLines last {} (t :: ts)

/-- The tokens of a `.mojo` file, with the error in its text. Each call
`source_location()` has its place (`placeCalls`), and each function that asks for that
of its own call has it too (`callerPlaces`). -/
def lexAll (source : String) : Lexed :=
  let lexed := lexLines source
  { lexed with tokens := callerPlaces source (placeCalls source (layout (source.toList.count '\n' + 1) lexed.tokens)) }

/-- The tokens of a `.mojo` file that has no error in its text. -/
def lex (source : String) : Except SyntaxError (List Token) :=
  let lexed := lexAll source
  match lexed.fileError with
  | some e => throw e
  | none => pure lexed.tokens

end MojoGrimoire.Parse
