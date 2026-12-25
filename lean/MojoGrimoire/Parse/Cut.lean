import MojoGrimoire.Parse.CutStatement

/-!
A file with its syntax errors cut out, in the order in which the compiler goes
through it (#1600).

The compiler reads each statement and checks its types before it reads the
next, and reads a declaration where it is first used. So where a syntax error
stands among the errors of types follows from the order of these. `cutFile`
puts a use of an unknown name (`syntaxName`) in the place of each syntax error,
one name for each: at the statement with the error, whose function ends there,
or in the signature that has it. The first error of types then says which error
comes first.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether the piece `p` has a syntax error of its own. -/
def FilePiece.isBroken (p : FilePiece) : Bool := !(parseTokens (fileTokens [p])).isOk

/-- The first syntax error of the file `ps`, and the piece it is in. -/
def pieceError (ps : List FilePiece) : Option (PieceKey × SyntaxError) :=
  match parseTokens (fileTokens ps) with
  | .ok _ => none
  | .error e => (pieceOfLine FilePiece.isBroken ps e.line).map (·, e)

/-- The error in the piece at `k` of the file `ps` when its body is `body`, if
it has one. -/
def errorWith (ps : List FilePiece) (k : PieceKey) (body : List Token) : Option SyntaxError :=
  (pieceError (changePiece ps k ({ · with body }))).bind fun (k', e) => if k' == k then some e else none

/-- The body `ts` of the function at `k` in the file `ps` with the syntax error
`n` after a statement among `starts` that is complete before it, on its line. A
`var` with only a name is not. -/
def cutBehind (ps : List FilePiece) (k : PieceKey) (ts : List Token) (n : Nat) (starts : List Start) :
    Option (List Token) :=
  starts.reverse.findSome? fun s =>
    let line := (ts.drop s.index).takeWhile (·.tok != .newline)
    (List.range line.length).reverse.findSome? fun i =>
      let body := ts.take (s.index + i + 1) ++ ⟨.sym ";", s.line⟩ :: endBlocks (markedLine n s.line) s.line s.opened
      if (s.word == "var" && i < 2) || (errorWith ps k body).isSome then none else some body

/-- The body `ts` of the function at `k` in the file `ps` with its syntax error
`e`, the error `n`, in the place of the statement that has it, and the error
that comes first: `e`, or one in the conditions of a chain, or in the heads of
the cases of a `match`, that holds this statement. A statement that is complete before the error is checked first. -/
def cutBody (ps : List FilePiece) (k : PieceKey) (ts : List Token) (n : Nat) (e : SyntaxError) :
    List Token × SyntaxError :=
  let all := bodyStarts 0 true true [] [] ts
  let starts := all.filter (·.line ≤ e.line)
  let chain := starts.getLast?.bind fun last =>
    let chains := (last.opened.reverse.map (·.chain)) ++
      (if last.word == "elif" || last.word == "else" then (all.filter fun s =>
        s.word == "if" && s.index < last.index && s.opened.length == last.opened.length).getLast?.toList.map (·.index)
       else if last.word == "case" then (all.filter fun s =>
        s.word == "match" && s.index < last.index && s.opened.length == last.opened.length).getLast?.toList.map (·.index)
       else if last.word == "if" || last.word == "match" then [last.index] else [])
    chains.findSome? fun i => do
      let s ← starts.find? fun s => s.index == i && (s.word == "if" || s.word == "match")
      if s.word == "if" then
        let e ← errorWith ps k (headsAt ts s)
        some (cutAt n ts s, e)
      else
        let e ← errorWith ps k (matchHeadsAt ts s)
        let body := cutMatch n ts s
        some (if (errorWith ps k body).isNone then body else cutAt n ts s, e)
  let unhandled := if e.message != noHandler then none else
    starts.reverse.findSome? fun s => (cutTry n e.line ts s).filter fun body => (errorWith ps k body).isNone
  if let some body := unhandled then (body, e) else
  chain.getD <|
    if let some body := (if e.message == notAtEnd then cutBehind ps k ts n starts else none) then (body, e) else
    (starts.reverse.findSome? fun s =>
      let line := if s.word == "with" then (ts.drop s.index).takeWhile (·.tok != .newline) else []
      let managers := (line.zipIdx.filter (·.1.tok == .sym ",")).reverse.map fun (_, i) => cutManagers n ts s i
      (managers ++ [cutAt n ts s, cutInside n ts s]).findSome? fun body =>
        if !body.isEmpty && (errorWith ps k body).isNone then some (body, e) else none).getD (markedLine n e.line, e)

/-- Whether the piece `p` has the name of a syntax error in its header. -/
def Piece.isMarked (p : Piece) : Bool := p.head.any fun t => match t.tok with
  | .ident x => x.startsWith syntaxPrefix
  | _ => false

/-- The function `name` on the line `line` whose signature is the syntax error
`n`, a method if `member` holds. -/
def markedFunction (n line : Nat) (name : Name) (member : Bool) : Piece :=
  let self : List Tok := if !member then [] else
    if name == "__init__" then [.ident "out", .ident "self", .sym ","] else [.ident "self", .sym ","]
  let head := [.ident "def", .ident name, .sym "("] ++ self ++
    [.ident "$x", .sym ":", .ident (syntaxName n), .sym ")", .sym ":"]
  { word := "def", name, head := head.map (⟨·, line⟩), body := emptyBlock line }

/-- The declaration `p` at file scope with the syntax error `n` in the place of
its signature: the signature of a function, the value of a constant, a trait
that a type inherits from, or, if `header` holds, the fields of a
struct whose header stays, with its initializers if the error is one of a field
(`field`). -/
def markedItem (n : Nat) (header field : Bool) (p : FilePiece) : FilePiece :=
  let line := (p.head.head?.map (·.line)).getD 0
  let at_ (ts : List Tok) : List Token := ts.map (⟨·, line⟩)
  match p.word with
  | "def" | "fn" => { markedFunction n line p.name false with }
  | "comptime" => { p with head := at_ [.ident "comptime", .ident p.name, .sym "=", .ident (syntaxName n), .newline], body := [] }
  | word =>
    if !typeWords.contains word then { p with gone := true } else
    -- The error stands before what tells a type with cases from a struct.
    if header && word != "trait" then
      let whole := p.head.map fun t => if t.tok == .ident word then { t with tok := .ident "struct" } else t
      let head := (whole.reverse.dropWhile fun t => t.tok == .newline || t.tok matches .indent _).reverse
      { p with head := head ++ at_ [.newline, .indent 1], body := at_ [.dedent]
               members := { head := at_ [.ident "var", .ident "$f", .sym ":", .ident (syntaxName n), .newline] } ::
                 if field then p.members.filter fun m => m.word == "def" && m.name == "__init__" else [] }
    else { p with head := at_ [.ident (if word == "trait" then word else "struct"), .ident p.name, .sym "(", .ident (syntaxName n), .sym ")", .sym ":"]
                  members := [], body := emptyBlock line }

/-- Whether the error on the line `line` is one inside a field of the type `p`,
whose members all start as members do. -/
def FilePiece.errorInField (p : FilePiece) (line : Nat) : Bool :=
  p.memberError.isNone &&
    ((p.members.filter (·.startsBy line)).getLast?.any fun m => m.word == "var" && !leftOf p.column line m.tokens)

/-- The method or constant `m` of a type with the syntax error `n` in the place
of its signature or of its value. -/
def markedMember (n : Nat) (m : Piece) : Piece :=
  let line := (m.head.head?.map (·.line)).getD 0
  if m.word == "def" then markedFunction n line m.name true else
    { m with head := [.ident "comptime", .ident m.name, .sym "=", .ident (syntaxName n), .newline].map (⟨·, line⟩), body := [] }

/-- The syntax errors found so far, the last one first, and where the first in
the order of the pieces is. -/
structure FirstSyntax where
  key : PieceKey
  error : SyntaxError
  errors : List SyntaxError

/-- The errors `f?`, if any, and the one `e` at `k`, where the first `mains`
declarations are those of the main file. -/
def FirstSyntax.add (mains : Nat) (f? : Option FirstSyntax) (k : PieceKey) (e : SyntaxError) : FirstSyntax :=
  match f? with
  | none => { key := k, error := e, errors := [e] }
  | some f => if k.before mains f.key then { key := k, error := e, errors := e :: f.errors }
      else { f with errors := e :: f.errors }

/-- Cuts what stands at the error `e` after a field or a constant of a type
that is complete, in the file `ps`, and gives where this member stands. A case is
no such member. The
member itself is read with its type, but the compiler reports what follows it
only when it goes through the methods, so that the error `n` is one there. -/
def cutAfterMember (ps : List FilePiece) (k : PieceKey) (n : Nat) (e : SyntaxError) :
    Option (List FilePiece × PieceKey) := do
  let item ← ps[k.item]?
  let (m, j) ← (item.members.zipIdx.filter (·.1.startsBy e.line)).getLast?
  if m.word == "def" || m.word == "case" || m.isMarked then none else
  let text := m.head.takeWhile (·.tok != .newline)
  let under := m.head.drop (text.length + 1)
  let below := under.head?.any (·.line ≤ e.line)
  if leftOf item.column e.line under then none else
  if !below && e.message != notAtEnd then none else
  let here : PieceKey := { item := k.item, member := some j }
  let late := (markedFunction n e.line (syntaxName n) true).tokens
  (List.range (text.length + 1)).reverse.findSome? fun i =>
    let ps := changePiece ps here ({ · with head := text.take i ++ ⟨.newline, e.line⟩ :: late })
    if i == 0 || (pieceError ps).any (·.2.line ≤ e.line) then none else some (ps, here)

/-- Puts a name in the place of each syntax error of the file `ps`: in a
function at the statement that has it, in a type after the member that it
follows, and for one in a signature, or in the members of a type, in the place
of this. The first `mains` declarations are those of the main file. -/
def cutErrors (mains : Nat) : Nat → List FilePiece → Option FirstSyntax → Option (List FilePiece × FirstSyntax)
  | 0, _, _ => none
  | fuel + 1, ps, found => match parseTokens (fileTokens ps) with
    | .ok _ => found.map (ps, ·)
    | .error e => do
      let k ← pieceOfLine FilePiece.isBroken ps e.line
      let p ← pieceAt ps k
      let n := (found.map (·.errors.length)).getD 0
      if p.word == "def" && (errorWith ps k (emptyBlock e.line)).isNone then
        let (body, e) := cutBody ps k p.body n e
        cutErrors mains fuel (changePiece ps k ({ · with body })) (FirstSyntax.add mains found k e)
      else if let some (ps, k) := cutAfterMember ps k n e then
        cutErrors mains fuel ps (FirstSyntax.add mains found k e)
      else
        let tries := match k.member with
          | none => [true, false].map fun header =>
              ps.modify k.item fun p => markedItem n header (p.errorInField e.line) p
          | some _ => [changePiece ps k (markedMember n)]
        let ps := (tries.find? fun ps => (pieceError ps).all (·.1 != k)).getD
          (changePiece ps k ({ · with gone := true }))
        cutErrors mains fuel ps (FirstSyntax.add mains found k e)

/-- The names that the tokens `ts` hold. -/
def namesIn (ts : List Token) : List Name := ts.filterMap fun t => match t.tok with
  | .ident x => some x
  | _ => none

/-- Whether the body `ts` is only `...`, as that of a method that a trait
requires. -/
def onlyDots (ts : List Token) : Bool := ts.all fun t =>
  t.tok == .sym "..." || t.tok == .newline || t.tok == .dedent || t.tok matches .indent _

/-- The file `ps` with nothing after the first error `f`: the bodies there are
empty, and what nothing before it uses is left out. Only the signatures and
the fields of the rest are read earlier than their place. -/
def emptyLater (mains : Nat) (ps : List FilePiece) (f : FirstSyntax) : List FilePiece :=
  let later (k : PieceKey) : Bool := f.key.before mains k
  let empty (k : PieceKey) (p : Piece) : Piece :=
    if p.word == "def" && later k && !onlyDots p.body then { p with body := emptyBlock 0 } else p
  let ps := ps.zipIdx.map fun (p, i) =>
    let members := p.members.zipIdx.map fun (m, j) => empty { item := i, member := some j } m
    { p with toPiece := empty { item := i } p.toPiece, members }
  let kept (used : List Name) (p : FilePiece) (i : Nat) : Bool :=
    !later { item := i } || used.contains p.name || p.name.isEmpty
  let use (used : List Name) : List Name :=
    (ps.zipIdx.filter fun (p, i) => kept used p i).flatMap fun (p, _) => namesIn p.tokens
  let used := (List.range ps.length).foldl (fun used _ => let new := use used
    if new.length == used.length then used else new) []
  ps.zipIdx.map fun (p, i) => if kept used p i then p else { p with gone := true }

/-- The file of the tokens `ts`, which has a syntax error, with a name in the
place of each, and the errors, if the pieces that have them can be told. In a
program of several files `mark` marks the names of the other files, whose
declarations come after those of the main file. -/
def cutFile (mark : String) (ts : List Token) : Option (List FilePiece × FirstSyntax) := do
  let ps := filePieces ts
  let mains := ps.findIdx (ofOtherFile mark ·.name)
  let (ps, f) ← cutErrors mains (3 * ps.length + (ps.map (·.members.length)).sum * 2 + 2) ps none
  some (emptyLater mains ps f, f)

end MojoGrimoire.Parse
