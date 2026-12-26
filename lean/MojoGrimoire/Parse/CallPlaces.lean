import MojoGrimoire.Parse.Places

/-!
The places of the callers of functions that ask for them, `call_location()`
(#1946).

A function that is always inlined can ask where it is called from. The place is
known where the call is written, as that of `source_location()` is
(`placeCalls`). So such a function has two parameters more here, the line
and the column of its call, and each call of it gives them. With
`inline_count=2` the function asks for the call of the function that calls it,
which then has these parameters too and passes them on.

The place that a function has which is not always inlined depends on the build. It can be
asked for and passed on, but a program that reads it is outside the subset: it is the
line 0 and the column 1 here. In the default value of a parameter, where no function runs,
there is no place.

A file where this does not tell every place keeps its text, and
`call_location` is outside the subset there: when a function that asks is used as a
value. Functions that share a name all take the places, since a call does not tell which
of them it calls, and so do all initializers of a struct.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The function that tells the place of the call of the function it stands in. -/
def callerFunction : Name := "call_location"

/-- The columns, from 1 and counted in bytes, of each `(` of the line `s` that stands in no text and no
comment. -/
def openingColumns (s : String) : List Nat :=
  let rec go (quote : Option Char) (column : Nat) : List Char → List Nat
    | [] => []
    | '\\' :: c :: cs => go quote (column + 1 + c.utf8Size) cs
    | c :: cs => match quote with
      | some q => go (if c == q then none else quote) (column + c.utf8Size) cs
      | none =>
        if c == '#' then [] else
        if c == '"' || c == '\'' then go (some c) (column + 1) cs else
        if c == '(' then column :: go none (column + 1) cs else go none (column + c.utf8Size) cs
  go none 1 s.toList

/-- Where a token stands: in the body of which function, by the place of its
`def`, and whether a call there has no place, as in a constant or the header of a
function. -/
structure Standing where
  owner : Option Nat := none
  placeless : Bool := false
  deriving Inhabited

/-- What `standings` knows before a token: the blocks and the brackets open, the function
whose header is read, the functions whose bodies are open, each with the number of blocks
at which it ends or none for one that ends with its line, and whether a constant is read. -/
structure StandingWalk where
  blocks : Nat := 0
  depth : Nat := 0
  header : Option Nat := none
  bodies : List (Nat × Option Nat) := []
  constant : Bool := false
  starts : Bool := true

/-- Where each of the tokens stands. -/
def standings (toks : List Tok) : List Standing :=
  let rec go (w : StandingWalk) (i : Nat) : List Tok → List Standing
    | [] => []
    | t :: ts =>
      let here : Standing := { owner := w.bodies.head?.map (·.1), placeless := w.header.isSome || w.constant }
      let depth := if [.sym "(", .sym "[", .sym "{"].contains t then w.depth + 1
        else if [.sym ")", .sym "]", .sym "}"].contains t then w.depth - 1 else w.depth
      let w := match t with
        | .newline => { w with starts := true, constant := false, bodies := w.bodies.dropWhile (·.2.isNone) }
        | .indent _ => { w with starts := true, blocks := w.blocks + 1 }
        | .dedent =>
          let blocks := w.blocks - 1
          { w with starts := true, blocks, bodies := w.bodies.dropWhile fun (_, n) => n.all (blocks ≤ ·) }
        | .ident "def" => { w with starts := false, header := some i }
        | .ident "comptime" => { w with starts := false, constant := w.starts && !["if", "for", "assert"].any fun k => ts.head? == some (Tok.ident k) }
        | .sym ":" => match w.header with
          | some d => if w.depth != 0 then w else
            let ends := match ts.head? with
              | some .newline | some (.indent _) => some w.blocks
              | _ => none
            { w with starts := false, header := none, bodies := (d, ends) :: w.bodies }
          | none => { w with starts := false }
        | _ => { w with starts := false }
      here :: go { w with depth } (i + 1) ts
  go {} 0 toks

/-- The number of tokens from an opening bracket to its closing one, both counted, when
the tokens start with one. -/
def bracketSpan : List Tok → Nat
  | .sym "[" :: ts => go 1 1 ts
  | _ => 0
where
  /-- The same after `n` tokens with `depth` brackets open. -/
  go (n depth : Nat) : List Tok → Nat
    | [] => n
    | t :: ts =>
      let depth := if [.sym "(", .sym "[", .sym "{"].contains t then depth + 1
        else if [.sym ")", .sym "]", .sym "}"].contains t then depth - 1 else depth
      if depth == 0 then n + 1 else go (n + 1) depth ts

/-- The decorators of the function whose `def` is at `d`: the lines before it that start
with `@`. -/
def decoratorLines (toks : Array Tok) (d : Nat) : List (List Tok) :=
  let rec go : Nat → Nat → List (List Tok)
    | 0, _ => []
    | n + 1, e =>
      let line := ((toks.extract 0 (e - 1)).toList.reverse.takeWhile fun
        | .newline | .indent _ | .dedent => false
        | _ => true).reverse
      if line.head? != some (.sym "@") then [] else line :: go n (e - line.length - 1)
  go d d

/-- Whether a function with the decorators `lines` is always inlined. -/
def alwaysInlined (lines : List (List Tok)) : Bool :=
  ["always", "nodebug"].any fun k => lines.contains [.sym "@", .ident "inline", .sym "(", .sym ".", .ident k, .sym ")"]

/-- A call in the tokens: the function's name, whether a value or a type stands before it, the
place of its `(`, and where it stands. -/
structure PlacedCall where
  name : Name
  member : Bool
  opening : Nat
  standing : Standing

/-- The hidden parameters for the line and the column of the `k`-th call outwards. -/
def callerParameters (k : Nat) : List Name := [s!"_line{k}", s!"_column{k}"]

/-- The tokens `toks` of the text `source` where each function that asks for the
place of its call has it from its callers, if the file imports `call_location`. -/
def callerPlaces (source : String) (toks : List Token) : List Token := Option.getD (dflt := toks) do
  guard (toks.any (·.tok == .ident callerFunction))
  let all := (toks.map (·.tok)).toArray
  let at_ (i : Nat) : Tok := all.getD i .newline
  let stands := (standings all.toList).toArray
  let size := all.size
  let after (i : Nat) : Nat := i + 1 + bracketSpan (all.extract (i + 1) size).toList
  let defs := (List.range size).filter fun i => at_ i == .ident "def"
  let nameAt (d : Nat) : Name := match at_ (d + 1) with
    | .ident x => x
    | _ => ""
  let hasReceiver (d : Nat) : Bool :=
    let o := after (d + 1)
    at_ (o + 1) == .ident "self" || at_ (o + 2) == .ident "self"
  let isMember (d : Nat) : Bool := nameAt d != "__init__" && (hasReceiver d || (decoratorLines all d).contains [.sym "@", .ident "staticmethod"])
  let structAt (i : Nat) : Name := (((List.range i).filter fun j => at_ j == .ident "struct").getLast?.map nameAt).getD ""
  -- An initializer is called by the name of its struct.
  let calledAs (d : Nat) : Name := if nameAt d == "__init__" then structAt d else nameAt d
  -- The questions, each with the number of calls outwards.
  let places := (List.range size).filter fun i => at_ i == .ident callerFunction && [.sym "(", .sym "["].contains (at_ (i + 1))
  -- With other brackets the question keeps them, and they are refused.
  let refused (i : Nat) : Bool := at_ (i + 1) == .sym "[" && !(all.extract i (after i)).contains (.ident "inline_count")
  let asked ← places.mapM fun i => do
    let o := after i
    guard (at_ o == .sym "(" && at_ (o + 1) == .sym ")")
    if o == i + 1 || refused i then return (i, o, 1)
    let [.sym "[", .ident "inline_count", .sym "=", .int k, .sym "]"] := (all.extract (i + 1) o).toList | none
    pure (i, o, k)
  let calls : List PlacedCall := (List.range size).filterMap fun i => match at_ i with
    | .ident x =>
      let o := after i
      if at_ o == .sym "(" && (i == 0 || at_ (i - 1) != .ident "def") then
        some ⟨if x == "Self" then structAt i else x, i != 0 && at_ (i - 1) == .sym ".", o, stands.getD i {}⟩
      else none
    | _ => none
  -- How many places each function takes, by its `def`.
  let needed (needs : List (Nat × Nat)) (c : PlacedCall) : Nat :=
    ((needs.find? fun (d, _) => calledAs d == c.name && isMember d == c.member).map (·.2)).getD 0
  let raised (needs : List (Nat × Nat)) (d n : Nat) : List (Nat × Nat) :=
    if (needs.lookup d).any (n ≤ ·) || n == 0 then needs else (d, n) :: needs.filter (·.1 != d)
  -- What the arguments of a question are that no caller answers.
  let unanswered (i k : Nat) : Option (List Tok) :=
    let s := stands.getD i {}
    if k == 0 then none else if s.placeless then some [.int 0, .int 0] else
    if s.owner.any fun d => alwaysInlined (decoratorLines all d) then none else some [.int 0, .int 1]
  let first ← asked.foldlM (init := []) fun needs (i, _, k) => do
    if k == 0 || (unanswered i k).isSome then return needs
    raised needs (← (stands.getD i {}).owner) k
  let shares (d e : Nat) : Bool := calledAs d == calledAs e && isMember d == isMember e
  let round (needs : List (Nat × Nat)) : Option (List (Nat × Nat)) := do
    let needs ← calls.foldlM (init := needs) fun acc c => do
      let n := needed needs c
      if n < 2 || c.standing.placeless then return acc
      raised acc (← c.standing.owner) (n - 1)
    -- A call does not tell which of the functions with its name it calls, so all take the places.
    pure <| defs.foldl (init := needs) fun acc e =>
      raised acc e (((acc.filter fun (d, _) => shares d e).map (·.2)).foldl max 0)
  let needs ← (List.range (defs.length + 1)).foldlM (fun needs _ => round needs) first
  guard ((← round needs).length == needs.length)
  -- The language itself calls a method with such a name, where no token shows it, and an
  -- initializer that copies, converts or makes a default value.
  let hidden (d : Nat) : Bool :=
    let head := (all.extract d size).toList.takeWhile (· != .newline)
    head.contains (.ident "copy") || head.contains (.ident "move") || (decoratorLines all d).contains [.sym "@", .ident "implicit"]
  guard (needs.all fun (d, _) => if nameAt d == "__init__" then !hidden d else !(nameAt d).startsWith "__")
  guard (!(needs.any (nameAt ·.1 == "__init__") && all.contains (.ident "Defaultable")))
  -- Those that pass on what another asks for are always inlined.
  let passing := (calls.filter fun c => needed needs c ≥ 2 && !c.standing.placeless).filterMap (·.standing.owner)
  guard (passing.all fun d => alwaysInlined (decoratorLines all d))
  -- No function that asks is a value.
  guard <| (List.range size).all fun i => match at_ i with
    | .ident x => (needs.all fun (d, _) => nameAt d != x) || at_ (after i) == .sym "("
    | _ => true
  let lines := (source.splitOn "\n").toArray
  let columnOf (o : Nat) : Option Nat := do
    let line := (toks[o]?).elim 0 (·.line)
    let same := (List.range size).filter fun i => at_ i == .sym "(" && (toks[i]?).any (·.line == line)
    let columns := openingColumns (lines.getD (line - 1) "")
    guard (columns.length == same.length)
    columns[same.idxOf o]?
  let place (o : Nat) (s : Standing) : Option (List Tok) := do
    if s.placeless then return [.int 0, .int 0]
    pure [.int ((toks[o]?).elim 0 (·.line)), .int (← columnOf o)]
  let listed (ts : List Tok) (next : Tok) : List Tok :=
    (ts.intersperse (.sym ",")) ++ if next == .sym ")" then [] else [.sym ","]
  let outer (n : Nat) : List Name := (List.range n).flatMap fun k => callerParameters (k + 1)
  let forCalls ← (calls.filter fun c => needed needs c != 0).mapM fun c => do
    let own ← place c.opening c.standing
    let n := needed needs c - 1
    let more := if c.standing.placeless then (outer n).map fun _ => .int 0 else (outer n).map .ident
    pure (c.opening, listed (own ++ more) (at_ (c.opening + 1)))
  let forDefs := needs.map fun (d, n) =>
    let o := after (d + 1)
    let params := (outer n).map fun x => [.ident x, .sym ":", .ident "Int"]
    let start := if at_ (o + 1) == .ident "self" then o + 1 else if at_ (o + 2) == .ident "self" then o + 2 else o
    let shown := ((params.map (· ++ [.sym ","])).flatten).dropLast
    if start == o then (o, shown ++ if at_ (o + 1) == .sym ")" then [] else [.sym ","]) else (start, .sym "," :: shown)
  let forAsked ← asked.mapM fun (i, o, k) => do
    let args ← if k == 0 then place o (stands.getD i {}) else
      pure ((unanswered i k).getD ((callerParameters k).map .ident))
    pure (o, listed args (at_ (o + 1)))
  let added := forCalls ++ forDefs ++ forAsked
  let dropped := (asked.filter fun (i, _, _) => !refused i).flatMap fun (i, o, _) => (List.range (o - i - 1)).map (i + 1 + ·)
  pure <| (toks.zipIdx.filter fun (_, i) => !dropped.contains i).flatMap fun (t, i) =>
    let t := if t.tok == .ident callerFunction then { t with tok := .ident placeFunction } else t
    t :: ((added.lookup i).getD []).map (⟨·, t.line⟩)

end MojoGrimoire.Parse
