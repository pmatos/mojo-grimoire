import MojoGrimoire.Parse.Pieces

/-!
The body of a function with a syntax error in the place of one of its statements,
or of a part of it, and nothing after this (#1600). `MojoGrimoire.Parse.Cut` tells
which statement it is.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- A block that is open at a statement: the word that starts its header, the
token at which this starts, and the token at which its chain of `if`, `elif`
and `else` starts, or the `match` of a `case` at the column of this. -/
structure HeldBlock where
  word : String
  start : Nat
  chain : Nat

/-- A statement of a body: the index of its first token and its line, and the
blocks open there, the innermost first. -/
structure Start where
  index : Nat
  line : Nat
  word : String
  opened : List HeldBlock

/-- The statements of the body `ts`, whose first token is at `i`, inside the
blocks `opened`; `start` says whether one starts here, `header` whether the line
before ends in the `:` of a block, and `last` is the one before in the same
block. A line at the column of no statement is one of its own. -/
def bodyStarts (i : Nat) (start header : Bool) (opened : List HeldBlock) (last : List HeldBlock) :
    List Token → List Start
  | [] => []
  | t :: ts => match t.tok with
    | .newline => bodyStarts (i + 1) true header opened last ts
    | .indent _ =>
      let block := last.head?.getD { word := "", start := i, chain := i }
      let rest := bodyStarts (i + 1) true false (block :: opened) [] ts
      if header then rest else { index := i, line := t.line, word := "", opened } :: rest
    | .dedent => bodyStarts (i + 1) true false (opened.drop 1) (opened.take 1) ts
    | .sym ";" => bodyStarts (i + 1) true false opened last ts
    | tok =>
      let header := tok == .sym ":"
      if !start then bodyStarts (i + 1) false header opened last ts else
      let word := match tok with
        | .ident w => w
        | _ => ""
      let chain := if ["elif", "else", "case"].contains word then last.head?.elim i (·.chain) else i
      { index := i, line := t.line, word, opened } ::
        bodyStarts (i + 1) false header opened [{ word, start := i, chain }] ts

/-- The start of the names that stand for syntax errors. No name of a program
holds the end of a line, and those that start with a `$` have a meaning. -/
def syntaxPrefix : String := "\nerror"

/-- The name, which nothing has, that stands for the syntax error `n`. -/
def syntaxName (n : Nat) : Name := syntaxPrefix ++ toString n

/-- The statement on the line `line` in the place of the syntax error `n`. -/
def markedLine (n line : Nat) : List Token :=
  [.ident "_", .sym "=", .ident (syntaxName n), .newline].map (⟨·, line⟩)

/-- The end of a body that is cut on the line `line` where the blocks `opened`
are open: the statement `last`, and the end of each block, with an `except` for
a `try`. -/
def endBlocks (last : List Token) (line : Nat) (opened : List HeldBlock) : List Token :=
  last ++ opened.flatMap fun b => ⟨.dedent, line⟩ ::
    if b.word == "try" then [⟨.ident "except", line⟩, ⟨.sym ":", line⟩] ++ emptyBlock line else []

/-- The body `ts` cut before its statement `s`, with the syntax error `n` in the
place of this. -/
def cutAt (n : Nat) (ts : List Token) (s : Start) : List Token :=
  -- The body itself, when it is a block, is the outermost.
  ts.take s.index ++ endBlocks (markedLine n s.line) s.line s.opened

/-- The heads of the chain of `if`, `elif` and `else` that starts `ts`, each
with an empty block. -/
def chainHeads : Nat → Bool → List Token → List Token
  | 0, _, _ => []
  | n + 1, first, ts =>
    let word := ts.head?.map (·.tok)
    if !(first && word == some (.ident "if") || word == some (.ident "elif") ||
      !first && word == some (.ident "else")) then [] else
    let line := ts.takeWhile (·.tok != .newline)
    match ts.drop line.length with
    | nl :: ind@⟨.indent _, l⟩ :: rest =>
      let (_, rest) := takeBlock 1 rest
      line ++ [nl, ind, ⟨.ident "pass", l⟩, ⟨.newline, l⟩, ⟨.dedent, l⟩] ++ chainHeads n false rest
    | nl :: rest => line ++ nl :: chainHeads n false rest
    | [] => line

/-- The body `ts` up to the chain of `if`, `elif` and `else` that starts at the
statement `s`, and the heads of this. The compiler reads all heads of a chain
before it checks a condition or reads a block. -/
def headsAt (ts : List Token) (s : Start) : List Token :=
  ts.take s.index ++ chainHeads ts.length true (ts.drop s.index) ++ endBlocks (emptyBlock s.line) s.line s.opened

/-- The heads of the cases of the `match` that starts `ts`, after its own, each
with an empty block. -/
def caseHeads : Nat → List Token → List Token
  | 0, _ => []
  | n + 1, ts =>
    if ts.head?.map (·.tok) != some (.ident "case") then [] else
    let line := ts.takeWhile (·.tok != .newline)
    match ts.drop line.length with
    | nl :: ind@⟨.indent _, l⟩ :: rest =>
      let (_, rest) := takeBlock 1 rest
      line ++ [nl, ind, ⟨.ident "pass", l⟩, ⟨.newline, l⟩, ⟨.dedent, l⟩] ++ caseHeads n rest
    | nl :: rest => line ++ nl :: caseHeads n rest
    | [] => line

/-- The body `ts` up to the `match` at the statement `s`, and the heads of its
cases (`headsAt`). -/
def matchHeadsAt (ts : List Token) (s : Start) : List Token :=
  let own := ts.drop s.index
  let line := own.takeWhile (·.tok != .newline)
  ts.take s.index ++ line ++ match own.drop line.length with
    | nl :: ind@⟨.indent _, l⟩ :: rest => nl :: ind :: caseHeads ts.length rest ++ endBlocks [⟨.dedent, l⟩] s.line s.opened
    | nl :: rest => nl :: caseHeads ts.length rest ++ endBlocks [] s.line s.opened
    | [] => []

/-- The body `ts` cut at the `match` `s`, one of whose heads has the syntax
error `n`: what the `match` takes is evaluated before that. -/
def cutMatch (n : Nat) (ts : List Token) (s : Start) : List Token :=
  let subject := ((ts.drop (s.index + 1)).takeWhile (·.tok != .newline)).dropLast
  let first := [Tok.ident "_", .sym "="].map (⟨·, s.line⟩) ++ subject ++ [⟨.newline, s.line⟩]
  ts.take s.index ++ endBlocks (first ++ markedLine n s.line) s.line s.opened

/-- The body `ts` with the syntax error `n` at the end of the block before the
statement `s`, which is that of a `try` when this is its `except` or its
`finally`. -/
def cutInside (n : Nat) (ts : List Token) (s : Start) : List Token :=
  let before := ts.take s.index
  if (before.getLast?.map (·.tok)) != some .dedent then [] else
  let block := { word := if s.word == "except" || s.word == "finally" then "try" else "", start := 0, chain := 0 }
  before.dropLast ++ endBlocks (markedLine n s.line) s.line (block :: s.opened)

/-- The body `ts` with the syntax error `n`, found on the line `line`, at the end
of the block of the `try` `s`, if neither an `except` nor a `finally` follows
it. The compiler has then read and checked the block, whose errors nothing
catches, as before a `finally`. -/
def cutTry (n line : Nat) (ts : List Token) (s : Start) : Option (List Token) :=
  let own := ts.drop s.index
  let head := own.takeWhile (·.tok != .newline)
  let (block, after) := match own.drop head.length with
    | nl :: ind@⟨.indent _, _⟩ :: rest => let (block, after) := takeBlock 1 rest; (nl :: ind :: block.dropLast, after)
    | rest => ([⟨.sym ";", s.line⟩], rest.drop 1)
  if s.word != "try" || (after.head?.map (·.tok)).any [.ident "except", .ident "finally"].contains then none else
    let last := markedLine n line ++ if block.length > 1 then [⟨.dedent, line⟩] else []
    some (ts.take s.index ++ head ++ block ++
      endBlocks (last ++ [⟨.ident "finally", line⟩, ⟨.sym ":", line⟩] ++ emptyBlock line) line s.opened)

/-- The body `ts` with the syntax error `n` in the place of the managers of the
`with` `s` after its `i`th token, a comma. -/
def cutManagers (n : Nat) (ts : List Token) (s : Start) (i : Nat) : List Token :=
  let at_ : List Tok → List Token := List.map (⟨·, s.line⟩)
  ts.take (s.index + i) ++ at_ [.sym ":", .newline, .indent 1] ++ endBlocks (markedLine n s.line ++ at_ [.dedent]) s.line s.opened

end MojoGrimoire.Parse
