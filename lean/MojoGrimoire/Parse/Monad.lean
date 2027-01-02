import MojoGrimoire.Parse.PlainLines
import MojoGrimoire.Core.Program
import MojoGrimoire.Core.TextTemplate

/-!
The parser's monad and its token helpers.

The parser reads tokens from the front of a list and may fail with a
syntax error at the line of the token it stopped at. It also records where
each statement starts, and where each function is declared.

This module is machinery of the implementation, not part of the language,
so the spec does not render it (`docs/decisions/spec.md#what-the-spec-is`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- A parameter in the brackets of a struct that has origin parameters: its
name, what a pointer with it may do when it is an origin, and how its argument
is given. One that only a position gives stands for `address_space`, whose one argument here,
`.generic`, has no effect. -/
structure HeldSlot where
  name : Name
  kind : Option PointerKind
  place : CtKind

/-- A function as declared: the struct whose member it is, if any, the line
of its `def`, the function, and whether it declares `raises`, which the
program of the core calculus does not record. A second `__init__` or
`__deinit__` of a struct replaces the first in the program, but each keeps
its declaration here, for the check of overloads and of the calls that may
raise (`MojoGrimoire.Parse.Subset`). -/
structure Declared where
  owner : Option Name
  line : Nat
  decl : FunDecl
  raises : Bool
  markers : Markers := {}
  static : Bool := false

/-- The parser's state: the tokens left to read; the lines where the
statements of the function being read start, last first; each function
read so far, as declared, with those lines in order, last first; and each
function declared so far, last first. The check of the constructs outside
the subset reports a line from them (`MojoGrimoire.Parse.Subset`). The names
in `locals` distinguish a subscript of a local `List` or `Array` from
a type application while reading a primary expression (#232). -/
structure PState where
  toks : List Token
  /-- The line of the token read last. -/
  last : Nat := 0
  lines : List Nat
  bodies : List (Declared × List Nat)
  declared : List Declared := []
  nextRef : Nat := 0
  locals : List Name := []
  /-- In a method of a trait, whether a body of `...` was read; none
  elsewhere, where `...` is no statement. -/
  ellipsis : Option Bool := none
  /-- The type parameters of the function last read, each with its bounds,
  `def g[T: K & L, U]`; empty for a function that is not generic. -/
  typeParams : List (Name × List Name) := []
  /-- The type parameters of the generic methods of the struct being read,
  each under `S.m`, until the struct is added to the program. -/
  memberGenerics : List (Name × List (Name × List Name)) := []
  /-- The default values of the parameters of the function being read, by
  parameter. -/
  paramDefaults : List (Name × Expr) := []
  /-- The number of t-strings read so far. -/
  templates : Nat := 0
  /-- The default values of the functions read so far, each under its
  name, or `S.m` for a method, and under its internal name for a later
  declaration of a name (`overloadName`). -/
  defaults : List (Name × List (Name × Expr)) := []
  /-- The number of parameters read so far of the function being read, and
  the markers `/` and `*` among them. -/
  paramCount : Nat := 0
  paramMarkers : Markers := {}
  /-- The markers of the functions read so far, under the names that
  `defaults` uses. -/
  markers : List (Name × Markers) := []
  /-- The decorators of the declarations read so far, as in the program. -/
  decorators : List (Name × List Decorator) := []
  /-- The names of the file's structs and of the library's errors. -/
  structs : List Name := []
  /-- The names of the file's structs and functions, and of the constants whose value is a
  literal, each with the type of that value: none of them is a trait. -/
  noTraits : List (Name × Option Name) := []
  /-- The names that the file imports. -/
  imports : List Name := []
  /-- The types of the library that extensions give members, each with whether one is an initializer. -/
  extended : List (Name × Bool) := []
  /-- The parameters in brackets and the claims of the declarations read so
  far that have more than plain type parameters, as in the program. -/
  signatures : List (Name × CtSig) := []
  /-- The constants read so far. -/
  constants : List CtConst := []
  /-- Whether the text being read is the library's own (#1770), which may
  apply the generic types that no program can name. -/
  library : Bool := false
  /-- Whether the file declares a method `cast`, so that `x.cast[DType.int8]()`
  may call it. -/
  ownCast : Bool := false
  /-- The names of the origin written in the type of a view last read, if
  it names one (`viewArgs`). -/
  viewOrigin : Option (List Name) := none
  /-- The type with cases being read, if one is, and those read so far. -/
  caseType : Option CaseType := none
  caseTypes : List CaseType := []
  /-- The origin parameters of the function being read, `[o: Origin]`, and
  what a pointer with each may do (#1822). -/
  originParams : List (Name × PointerKind) := []
  /-- The parameters `ref [o] x: T` of each origin parameter `o` of the function
  being read that no pointer among its parameters has (#1822). -/
  sharedParams : List (Name × List Name) := []
  /-- The structs of the file that have origin parameters, each with all its
  parameters (`heldStructsOf`). -/
  heldStructs : List (Name × List HeldSlot) := []
  /-- The origin parameters of the struct being read, each as `Self.o`. -/
  ownOrigins : List (Name × PointerKind) := []
  /-- Whether the type being read stands inside a type of tuples or of optional
  values, whose values hold what it describes. -/
  inHolder : Bool := false
  /-- Whether the type being read is an argument in the brackets of another type, `List[V]` (#2509). -/
  bracketed : Bool := false
  /-- Whether the type being read is that of a parameter, in which `_` leaves an origin to what is passed. -/
  ofParameter : Bool := false
  /-- The struct being read, if it has origin parameters. -/
  ownStruct : Name := ""
  /-- Whether a `raise` of a t-string was read (#1820). -/
  raisedTemplate : Bool := false
  /-- The constants of the file that name an origin of the library (#1903),
  each with that name. -/
  originNames : List (Name × Name) := []

/-- The parser's monad: its state, and failure with a syntax error. -/
abbrev P := StateT PState (Except SyntaxError)

/-- Read a block with additional local names, restoring the enclosing
scope for the next statement or function. -/
def withLocals {α : Type} (xs : List Name) (p : P α) : P α := do
  let outer := (← get).locals
  modify fun s => { s with locals := xs ++ outer }
  let r ← p
  modify fun s => { s with locals := outer }
  pure r

/-- The next token, if any. -/
def peek : P (Option Tok) := do pure ((← get).toks.head?.map (·.tok))

/-- The token after the next one, if any. -/
def peek2 : P (Option Tok) := do pure ((← get).toks.drop 1 |>.head? |>.map (·.tok))

/-- The token after the next two, if any. -/
def peek3 : P (Option Tok) := do pure ((← get).toks.drop 2 |>.head? |>.map (·.tok))

/-- The line of the next token. -/
def curLine : P Nat := do pure ((← get).toks.head?.map (·.line) |>.getD 0)

/-- Records that a statement starts at the next token. -/
def markStmt : P Unit := do
  let l ← curLine
  modify fun s => { s with lines := l :: s.lines }

/-- The t-string whose texts and holes `parts` reads, with its number, which tells its type from that of any
other (#1820). -/
def template (parts : P (List Expr)) : P Expr := do
  let k ← modifyGet fun s => (s.templates, { s with templates := s.templates + 1 })
  pure (.call templateCall (.int k :: (← parts)))

/-- Fails with a syntax error at the next token. -/
def fail {α : Type} (message : String) : P α := do throw ⟨← curLine, message⟩

/-- The lines `lines` of the statements read, last first, with that of a `try`
once more before those read since it, for the statement that `else` or
`finally` adds around it. `start` holds the lines up to the `try`. -/
def linesFromTry (start lines : List Nat) : List Nat :=
  lines.take (lines.length - start.length) ++ start.take 1 ++ start

/-- Reads the block that a `try` protects, by `p`. One that raises a
t-string is outside the subset: its error is no `Error` but the t-string,
whose holes may name what the `try` declares (#1820). -/
def raisingBlock {α : Type} (p : P α) : P α := do
  modify fun s => { s with raisedTemplate := false }
  let body ← p
  if (← get).raisedTemplate then fail "outside the subset: a `raise` of a t-string in a `try`"
  pure body

/-- Fails with a syntax error where something is missing: after the token
read last, when the next one stands on a later line. The end of a
statement has the line of what is missing there (`Layout.breakLine`). A `var`
or `ref` is read as part of what is before it, and is where the error is. -/
def failMissing {α : Type} (message : String) : P α := do
  let st ← get
  let here := st.last == 0 || st.toks.head?.any fun t => t.tok == .newline || t.tok == .ident "var" || t.tok == .ident "ref"
  let line ← curLine
  throw ⟨if here then line else min line st.last, message⟩

/-- Fails with a syntax error at the token read last. -/
def failBefore {α : Type} (message : String) : P α := do throw ⟨(← get).last, message⟩

/-- Reads the next token. -/
def next : P Tok := do
  match (← get).toks with
  | t :: rest => modify (fun s => { s with toks := rest, last := t.line }); pure t.tok
  | [] => fail "unexpected end of file"

/-- Whether the next token is the symbol `s`. -/
def atSym (s : String) : P Bool := do pure ((← peek) == some (.sym s))

/-- Whether the next token is the name or keyword `k`. -/
def atKw (k : String) : P Bool := do pure ((← peek) == some (.ident k))

/-- Reads the symbol `s` if it is next, and says whether it was. -/
def acceptSym (s : String) : P Bool := do
  if ← atSym s then let _ ← next; pure true else pure false

/-- Reads the keyword `k` if it is next, and says whether it was. -/
def acceptKw (k : String) : P Bool := do
  if ← atKw k then let _ ← next; pure true else pure false

/-- Reads the symbol `s`, or fails. -/
def expectSym (s : String) : P Unit := do
  unless ← acceptSym s do failMissing s!"expected `{s}`"

/-- Reads the keyword `k`, or fails. -/
def expectKw (k : String) : P Unit := do
  unless ← acceptKw k do failMissing s!"expected `{k}`"

/-- The error of what stands after a statement that is complete. -/
def notAtEnd : String := "expected the end of the line"

/-- The message of the syntax error where what follows the block of a `try` is
neither an `except` nor a `finally`. -/
def noHandler : String := "expected 'except' or 'finally' block"

/-- Reads the end of a logical line, or fails. -/
def expectNewline : P Unit := do
  unless (← peek) == some .newline do fail notAtEnd
  let _ ← next

/-- Skips the ends of empty logical lines. -/
def skipNewlines : Nat → P Unit
  | 0 => pure ()
  | fuel + 1 => do if (← peek) == some .newline then let _ ← next; skipNewlines fuel

/-- Reads with `p` the types of what a value holds, where the type of a view
names its origin as that of a pointer does, when `names` holds (#1822). -/
def insideHolder {α : Type} (names : Bool) (p : P α) : P α := do
  let outer := (← get).inHolder
  modify fun s => { s with inHolder := names }
  let r ← p
  modify fun s => { s with inHolder := outer }
  pure r

/-- Reads with `p` a type that is an argument in the brackets of another when `within` holds, and one that stands by
itself otherwise. -/
def asArgument {α : Type} (within : Bool) (p : P α) : P α := do
  let outer := (← get).bracketed
  modify fun s => { s with bracketed := within }
  let r ← p
  modify fun s => { s with bracketed := outer }
  pure r

/-- Reads with `p` the type of a parameter of a function, or any other type when `holds` is false. -/
def asParameter {α : Type} (p : P α) (holds : Bool := true) : P α := do
  let outer := (← get).ofParameter
  modify fun s => { s with ofParameter := holds }
  let r ← p
  modify fun s => { s with ofParameter := outer }
  pure r

end MojoGrimoire.Parse
