import MojoGrimoire.Parse.Pieces

/-!
What stands before the first syntax error of a file, in the order in which the
compiler goes through it (#1600).

The compiler reads each statement and checks its types before it reads the
next, so a type error before the first syntax error comes first. `cutFile`
finds the first syntax error in the order of the pieces (`PieceKey`) and makes
the file of what stands before it: the function with the error ends before the
statement that has it, and what comes later is empty. A declaration whose
signature has an error is read where it is first used, and so the error comes
there.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- A block that is open at a statement: the word that starts its header, the
token at which this starts, and the token at which its chain of `if`, `elif`
and `else` starts. -/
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
blocks `opened`; `start` says whether one starts here, and `last` is the one
before in the same block. -/
def bodyStarts (i : Nat) (start : Bool) (opened : List HeldBlock) (last : List HeldBlock) : List Token → List Start
  | [] => []
  | t :: ts => match t.tok with
    | .newline => bodyStarts (i + 1) true opened last ts
    | .indent _ => match last with
      | b :: _ => bodyStarts (i + 1) true (b :: opened) [] ts
      | [] => bodyStarts (i + 1) true ({ word := "", start := i, chain := i } :: opened) [] ts
    | .dedent => bodyStarts (i + 1) true (opened.drop 1) (opened.take 1) ts
    | .sym ";" => bodyStarts (i + 1) true opened last ts
    | tok =>
      if !start then bodyStarts (i + 1) false opened last ts else
      let word := match tok with
        | .ident w => w
        | _ => ""
      let chain := if word == "elif" || word == "else" then last.head?.elim i (·.chain) else i
      { index := i, line := t.line, word, opened } ::
        bodyStarts (i + 1) false opened [{ word, start := i, chain }] ts

/-- The end of a body that is cut on the line `line` where the blocks `opened`
are open: a `pass`, and the end of each block, with an `except` for a
`try`. -/
def endBlocks (line : Nat) (opened : List HeldBlock) : List Token :=
  let pass : List Token := [⟨.ident "pass", line⟩, ⟨.newline, line⟩]
  pass ++ opened.flatMap fun b => ⟨.dedent, line⟩ ::
    if b.word == "try" then [⟨.ident "except", line⟩, ⟨.sym ":", line⟩] ++ pass else []

/-- The body `ts` cut before its statement `s`. -/
def cutAt (ts : List Token) (s : Start) : List Token :=
  -- The body itself, when it is a block, is the outermost.
  ts.take s.index ++ endBlocks s.line s.opened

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
  ts.take s.index ++ chainHeads ts.length true (ts.drop s.index) ++ endBlocks s.line s.opened

/-- The first syntax error of the file `ps`, and the piece it is in. -/
def pieceError (ps : List FilePiece) : Option (PieceKey × SyntaxError) :=
  match parseTokens (fileTokens ps) with
  | .ok _ => none
  | .error e => (pieceOfLine ps e.line).map (·, e)

/-- The error in the piece at `k` of the file `ps` when its body is `body`, if
it has one. -/
def errorWith (ps : List FilePiece) (k : PieceKey) (body : List Token) : Option SyntaxError :=
  (pieceError (changePiece ps k ({ · with body }))).bind fun (k', e) => if k' == k then some e else none

/-- What is left of the body `ts` of the function at `k` in the file `ps`,
before the statement with its error `e`, which starts before the token at
`stop`, and the error that comes first: `e`, or one in the conditions of a
chain that holds this statement. -/
def cutBody (ps : List FilePiece) (k : PieceKey) (ts : List Token) (e : SyntaxError) (stop : Start → Bool) :
    List Token × SyntaxError :=
  let starts := (bodyStarts 0 true [] [] ts).filter stop
  let chain := starts.getLast?.bind fun last =>
    let chains := (last.opened.reverse.map (·.chain)) ++
      (if last.word == "elif" || last.word == "else" then ((bodyStarts 0 true [] [] ts).filter fun s =>
        s.word == "if" && s.index < last.index && s.opened.length == last.opened.length).getLast?.toList.map (·.index)
       else if last.word == "if" then [last.index] else [])
    chains.findSome? fun i => do
      let s ← starts.find? fun s => s.index == i && s.word == "if"
      let e ← errorWith ps k (headsAt ts s)
      some (cutAt ts s, e)
  chain.getD <| (starts.reverse.findSome? fun s =>
    let body := cutAt ts s
    if (errorWith ps k body).isNone then some (body, e) else none).getD (emptyBlock e.line, e)

/-- A declaration that is left out, since its signature has the syntax error
`error`, and the type `owner` that it is a member of, which is empty for a
declaration at file scope. -/
structure Broken where
  name : Name
  error : SyntaxError
  owner : Name := ""

/-- The first syntax error found so far, where it is, the declarations that
have one in their signature, and the types that are read before it for the
sake of such a member. -/
structure FirstSyntax where
  key : PieceKey
  error : SyntaxError
  broken : List Broken := []
  read : List Name := []

/-- The first error of `f?`, if any, and the one `e` at `k`. -/
def FirstSyntax.add (f? : Option FirstSyntax) (k : PieceKey) (e : SyntaxError) (broken : List Broken) : FirstSyntax :=
  let broken := broken.filter (!·.name.isEmpty)
  match f? with
  | none => { key := k, error := e, broken }
  | some f => if k.before f.key then { key := k, error := e, broken := f.broken ++ broken }
      else { f with broken := f.broken ++ broken }

/-- Cuts what stands on the line `line` after a field or a constant of a type
that is complete, in the file `ps`, and gives where this member stands. The
member itself is read with its type, but the compiler reports what follows it
only when it goes through the methods. -/
def cutAfterMember (ps : List FilePiece) (k : PieceKey) (line : Nat) : Option (List FilePiece × PieceKey) := do
  let item ← ps[k.item]?
  let (m, j) ← (item.members.zipIdx.filter (·.1.startsBy line)).getLast?
  if m.word == "def" then none else
  let text := m.head.takeWhile (·.tok != .newline)
  let here : PieceKey := { item := k.item, member := some j }
  (List.range text.length).reverse.findSome? fun n =>
    let ps := changePiece ps here ({ · with head := text.take n ++ m.head.drop text.length })
    if (pieceError ps).any (·.2.line ≤ line) then none else some (ps, here)

/-- Cuts each piece with a syntax error in the file `ps`: a function before
the statement that has it, a member of a type after it is complete, and a
declaration with one in its signature, or a type with one in its members,
whole. -/
def cutErrors : Nat → List FilePiece → Option FirstSyntax → Option (List FilePiece × FirstSyntax)
  | 0, _, _ => none
  | n + 1, ps, found => match parseTokens (fileTokens ps) with
    | .ok _ => found.map (ps, ·)
    | .error e => do
      let k ← pieceOfLine ps e.line
      let p ← pieceAt ps k
      if p.word == "def" && (errorWith ps k (emptyBlock e.line)).isNone then
        let (body, e) := cutBody ps k p.body e (·.line ≤ e.line)
        cutErrors n (changePiece ps k ({ · with body })) (FirstSyntax.add found k e [])
      else if let some (ps, k) := if e.message == notAtEnd then cutAfterMember ps k e.line else none then
        cutErrors n ps (FirstSyntax.add found k e [])
      else
        cutErrors n (changePiece ps k ({ · with gone := true })) (FirstSyntax.add found k e
          [{ name := p.name, error := e, owner := if k.member.isSome then (ps[k.item]?).elim "" (·.name) else "" }])

/-- The names that the tokens `ts` hold. -/
def namesIn (ts : List Token) : List Name := ts.filterMap fun t => match t.tok with
  | .ident x => some x
  | _ => none

/-- Cuts the first piece of the file `ps`, before the first error `f`, that
uses a declaration whose signature has an error: this is read there, and its
error comes first. -/
def cutUses : Nat → List FilePiece → FirstSyntax → List FilePiece × FirstSyntax
  | 0, ps, f => (ps, f)
  | n + 1, ps, f =>
    let error (t : Token) : Option Broken := match t.tok with
      | .ident x => f.broken.find? (·.name == x)
      | _ => none
    let use := (pieceOrder ps).findSome? fun (k, p) =>
      if !(k.before f.key || k == f.key) then none else
      let whole := match ps[k.item]?, k.member with
        | some item, none => p.head ++ item.members.flatMap fun (m : Piece) => if m.isLate then [] else m.tokens
        | _, _ => p.head
      (whole.findSome? error).map (k, p, none, ·) <|>
        p.body.zipIdx.findSome? fun (t, i) => (error t).map (k, p, some i, ·)
    match use with
    | none => (ps, f)
    | some (k, p, none, b) =>
      cutUses n (changePiece ps k ({ · with gone := true }))
        { key := k, error := b.error, broken := f.broken ++ [{ b with name := p.name }], read := [b.owner] }
    | some (k, p, some i, b) =>
      let (body, _) := cutBody ps k p.body b.error (·.index ≤ i)
      cutUses n (changePiece ps k ({ · with body })) { f with key := k, error := b.error, read := [b.owner] }

/-- Whether the body `ts` is only `...`, as that of a method that a trait
requires. -/
def onlyDots (ts : List Token) : Bool := ts.all fun t =>
  t.tok == .sym "..." || t.tok == .newline || t.tok == .dedent || t.tok matches .indent _

/-- The file `ps` with nothing after the first error `f`: the bodies there are
empty, and what nothing before it uses is left out. Only the signatures and
the fields of the rest are read earlier than their place. -/
def emptyLater (ps : List FilePiece) (f : FirstSyntax) : List FilePiece :=
  let later (k : PieceKey) : Bool := f.key.before k
  let empty (k : PieceKey) (p : Piece) : Piece :=
    if p.word == "def" && later k && !onlyDots p.body then { p with body := emptyBlock 0 } else p
  let ps := ps.zipIdx.map fun (p, i) =>
    let members := p.members.zipIdx.map fun (m, j) => empty { item := i, member := some j } m
    { p with toPiece := empty { item := i } p.toPiece, members }
  let kept (used : List Name) (p : FilePiece) (i : Nat) : Bool :=
    !later { item := i } || used.contains p.name || p.name.isEmpty
  let use (used : List Name) : List Name :=
    f.read ++ (ps.zipIdx.filter fun (p, i) => kept used p i).flatMap fun (p, _) => namesIn p.tokens
  let used := (List.range ps.length).foldl (fun used _ => let new := use used
    if new.length == used.length then used else new) f.read
  ps.zipIdx.map fun (p, i) => if kept used p i then p else { p with gone := true }

/-- The file of the tokens `ts`, which has a syntax error, up to the first in
the compiler's order, and this error, if the piece that has it can be told. -/
def cutFile (ts : List Token) : Option (List FilePiece × FirstSyntax) := do
  let ps := filePieces ts
  let (ps, f) ← cutErrors (2 * ps.length + (ps.map (·.members.length)).sum + 2) ps none
  let (ps, f) := cutUses (ts.length + 1) ps f
  some (emptyLater ps f, f)

end MojoGrimoire.Parse
