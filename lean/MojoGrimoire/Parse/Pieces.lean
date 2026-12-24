import MojoGrimoire.Parse.Subset

/-!
The declarations of a file as pieces of its tokens (#1600), so that a broken
one can be left out or cut short while the others are read.

A piece is a function, a type with its members, or another line at file scope
or in a type. The compiler goes through the pieces in two rounds: the
functions and the types, with the fields of these, from top to bottom, and
then the methods and the constants of all types (`PieceKey`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The tokens `ts` up to the end of the block that `depth` blocks enclose,
its last `dedent` included, and the tokens after it. -/
def takeBlock : Nat → List Token → List Token × List Token
  | _, [] => ([], [])
  | depth, t :: ts =>
    let depth' := match t.tok with
      | .indent _ => depth + 1
      | .dedent => depth - 1
      | _ => depth
    if depth' == 0 then ([t], ts) else
      let (block, rest) := takeBlock depth' ts
      (t :: block, rest)

/-- The first line of `ts` with the block under it, if any, and the tokens
after them. -/
def takeLine (ts : List Token) : List Token × List Token :=
  let line := ts.takeWhile (·.tok != .newline)
  match ts.drop line.length with
  | nl :: rest => match rest with
    | ⟨.indent _, _⟩ :: _ =>
      let (block, rest) := takeBlock 0 rest
      (line ++ nl :: block, rest)
    | _ => (line ++ [nl], rest)
  | [] => (line, [])

/-- The tokens `ts` up to the first `:` outside brackets, of which `depth` are
open, and the tokens after it. -/
def takeHead : Nat → List Token → List Token × List Token
  | _, [] => ([], [])
  | depth, t :: ts =>
    if t.tok == .newline || depth == 0 && t.tok == .sym ":" then
      if t.tok == .newline then ([], t :: ts) else ([t], ts)
    else
      let depth := match t.tok with
        | .sym "(" | .sym "[" | .sym "{" => depth + 1
        | .sym ")" | .sym "]" | .sym "}" => depth - 1
        | _ => depth
      let (head, rest) := takeHead depth ts
      (t :: head, rest)

/-- The words that start a type, whose members are pieces of their own. -/
def typeWords : List String := ["struct", "enum", "union", "trait"]

/-- One declaration: the word that starts it after its decorators, its name,
if it has one, its tokens up to the `:` of its header, those of its body, and
whether it is left out. A line that is no header is all `head`. -/
structure Piece where
  word : String := ""
  name : Name := ""
  head : List Token
  body : List Token := []
  gone : Bool := false

/-- The tokens of a piece. -/
def Piece.tokens (p : Piece) : List Token := if p.gone then [] else p.head ++ p.body

/-- The piece of the tokens `line`, of a line and its block, after the lines
`above` of its decorators. -/
def pieceOf (above line : List Token) : Piece :=
  let named (word : String) (ts : List Token) : Piece :=
    let name := match ts.head?.map (·.tok) with
      | some (.ident x) => x
      | _ => ""
    if word == "def" || typeWords.contains word then
      let (head, body) := takeHead 0 line
      { word, name, head := above ++ head, body }
    else { word, name, head := above ++ line }
  match line with
  | ⟨.ident "async", _⟩ :: _ :: ts => named "async" ts
  | ⟨.ident w, _⟩ :: ts => if ["def", "fn", "comptime"].contains w || typeWords.contains w then named w ts else { word := w, head := above ++ line }
  | _ => { head := above ++ line }

/-- The pieces of the lines `ts`, a decorator with what it stands before,
whose lines are `above`. -/
def splitPieces : Nat → List Token → List Token → List Piece
  | 0, above, ts => [{ head := above ++ ts }]
  | _, above, [] => if above.isEmpty then [] else [{ head := above }]
  | n + 1, above, ts@(t :: _) =>
    let (line, rest) := takeLine ts
    if t.tok == .sym "@" then splitPieces n (above ++ line) rest
    else pieceOf above line :: splitPieces n [] rest

/-- A declaration at file scope, with the members of a type. The body of a
type's own piece is the end of its block. -/
structure FilePiece extends Piece where
  members : List Piece := []

/-- An empty body, on the line `line`. -/
def emptyBlock (line : Nat) : List Token := [⟨.ident "pass", line⟩, ⟨.newline, line⟩]

/-- The tokens of a declaration with its members. A type whose members are all
left out has an empty body. -/
def FilePiece.tokens (p : FilePiece) : List Token :=
  if p.gone then [] else
  let inside := p.members.flatMap Piece.tokens
  p.head ++ (if inside.isEmpty && !p.members.isEmpty then emptyBlock 0 else inside) ++ p.body

/-- The members of the type `p`, taken out of its body: a block, or the
declarations on the line of its header. -/
def withMembers (p : Piece) : FilePiece :=
  if !typeWords.contains p.word then { p with } else
  match p.body with
  | nl :: ind@⟨.indent _, _⟩ :: rest =>
    let inside := rest.dropLast
    { p with head := p.head ++ [nl, ind], members := splitPieces (inside.length + 1) [] inside
             body := rest.drop inside.length }
  | _ => { p with }

/-- The declarations of the file of the tokens `ts`. -/
def filePieces (ts : List Token) : List FilePiece := (splitPieces (ts.length + 1) [] ts).map withMembers

/-- The tokens of the file that the declarations `ps` make. -/
def fileTokens (ps : List FilePiece) : List Token := ps.flatMap FilePiece.tokens

/-- Where a piece stands in the order in which the compiler goes through a
file: the round, the declaration at file scope, and the member, from 1, in
the second round. -/
structure PieceKey where
  item : Nat
  member : Option Nat := none
  deriving BEq

/-- Whether the piece at `a` comes before the one at `b`, where the first
`mains` declarations are those of the main file, whose members come before the
other files. -/
def PieceKey.before (mains : Nat) (a b : PieceKey) : Bool :=
  if a.item < mains && b.item ≥ mains then true else
  if a.item ≥ mains && b.item < mains then false else
  match a.member, b.member with
  | none, none => a.item < b.item
  | none, some _ => true
  | some _, none => false
  | some i, some j => a.item < b.item || a.item == b.item && i < j

/-- The piece at `k` in the file `ps`. -/
def pieceAt (ps : List FilePiece) (k : PieceKey) : Option Piece := do
  let p ← ps[k.item]?
  match k.member with
  | none => p.toPiece
  | some j => p.members[j]?

/-- The file `ps` with `f` of the piece at `k` in its place. -/
def changePiece (ps : List FilePiece) (k : PieceKey) (f : Piece → Piece) : List FilePiece :=
  ps.modify k.item fun p => match k.member with
    | none => { p with toPiece := f p.toPiece }
    | some j => { p with members := p.members.modify j f }

/-- Whether the member `m` of a type is read after all functions. -/
def Piece.isLate (m : Piece) : Bool := m.word == "def" || m.word == "comptime"

/-- The pieces of the file `ps` in the order in which the compiler goes
through them, with where each stands: only a method and a constant of a type
are pieces of their own. A field goes with its type. -/
def pieceOrder (ps : List FilePiece) : List (PieceKey × Piece) :=
  let items := ps.zipIdx.filter (!·.1.gone)
  items.map (fun (p, i) => ({ item := i }, p.toPiece)) ++ items.flatMap fun (p, i) =>
    p.members.zipIdx.filterMap fun (m, j) =>
      if m.isLate && !m.gone then some ({ item := i, member := some j }, m) else none

/-- Whether the piece starts on the line `line` or before. The end of the file
is no piece. -/
def Piece.startsBy (p : Piece) (line : Nat) : Bool :=
  !p.gone && p.head.head?.any fun t => t.line ≤ line && t.tok != .newline

/-- The column of the members of the type `p`, or 0 when they stand on the line
of its header. -/
def FilePiece.column (p : FilePiece) : Nat :=
  match p.head.getLast?.map (·.tok) with
  | some (Tok.indent c) => c
  | _ => 0

/-- Whether a line of the tokens `ts`, up to the line `line`, stands left of the
column `column`. -/
def leftOf (column line : Nat) (ts : List Token) : Bool := ts.any fun t => match t.tok with
  | .indent c => t.line ≤ line && c < column
  | _ => false

/-- The first error of the members of the type `p` that is one of a name, or of
what is no member (`memberLineError`). -/
def FilePiece.memberError (p : FilePiece) : Option SyntaxError :=
  walkLines (memberLineError (p.word == "enum" || p.word == "union")) true {} (p.members.flatMap Piece.tokens)

/-- Which piece of the file `ps` the line `line` belongs to: the last that
starts there or before, and a type itself for a field, for a member that has
no name or is none (`FilePiece.memberError`), or for a line that stands left of the
members. Of several on one line, it is the first that is `broken`. -/
def pieceOfLine (broken : FilePiece → Bool) (ps : List FilePiece) (line : Nat) : Option PieceKey := do
  let start (p : FilePiece) : Nat := (p.head.head?.map (·.line)).getD 0
  let before := ps.zipIdx.filter (·.1.startsBy line)
  let top := (before.map (start ·.1)).foldl max 0
  let last := before.filter (start ·.1 == top)
  let (p, i) ← (if last.length ≤ 1 then none else last.find? (broken ·.1)) <|> last.getLast?
  if p.memberError.isSome then return { item := i }
  let some (m, j) := (p.members.zipIdx.filter (·.1.startsBy line)).getLast? | some { item := i }
  some { item := i, member := if m.isLate && !leftOf p.column line m.tokens then some j else none }

end MojoGrimoire.Parse
