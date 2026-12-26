import MojoGrimoire.Core.Library
import MojoGrimoire.Parse.Places

/-!
The places of the asserts of `std.testing` (#1824).

The error of an assert that does not hold starts with the place of its call: the line
and the column of its `(`, as `source_location()` gives them. A program is read as
tokens, which do not keep the column. So each call gets its place here, where the text
is at hand, as one more argument that no program can give (`placeKeyword`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The line and the column, from 1, of each `(` of the text `source` that stands in no
text and no comment. -/
def openingPlaces (source : String) : List (Nat × Nat) :=
  let rec go (quote : Option (List Char)) (comment : Bool) (skip line column : Nat) : List Char → List (Nat × Nat)
    | [] => []
    | c :: cs =>
      if skip != 0 then go quote comment (skip - 1) (if c == '\n' then line + 1 else line) (if c == '\n' then 1 else column + 1) cs else
      if c == '\n' then go (quote.filter (·.length == 3)) false 0 (line + 1) 1 cs else
      if comment then go quote true 0 line (column + 1) cs else
      match quote with
      | some q =>
        if c == '\\' then go quote false 1 line (column + 1) cs
        else if q.isPrefixOf (c :: cs) then go none false (q.length - 1) line (column + 1) cs
        else go quote false 0 line (column + 1) cs
      | none =>
        if c == '"' || c == '\'' then
          let q := if [c, c, c].isPrefixOf (c :: cs) then [c, c, c] else [c]
          go (some q) false (q.length - 1) line (column + 1) cs
        else if c == '(' then (line, column) :: go none false 0 line (column + 1) cs
        else go none (c == '#') 0 line (column + 1) cs
  go none false 0 1 1 source.toList

/-- The functions of `std.testing` whose errors hold the place of the call. -/
def placedAsserts : List Name := "assert_raises" :: assertFunctions

/-- The names that the tokens `toks` give the functions of `placedAsserts` by an import of
`std.testing`, and those that stand for the module itself. -/
def assertNames (toks : List Tok) : List Name × List Name :=
  let rec go (modules : List Name) (imported : Bool) : List Tok → List Name × Bool
    | .ident "testing" :: .ident "import" :: ts => go modules true ts
    | .ident "testing" :: .ident "as" :: .ident x :: ts => go (x :: modules) imported ts
    | _ :: ts => go modules imported ts
    | [] => (modules, imported)
  let (modules, imported) := go ["testing"] false toks
  let pairs := toks.zip (toks.drop 1)
  let own (x : Name) := pairs.any fun (a, b) =>
    b == .ident x && [.ident "def", .ident "struct", .ident "var"].contains a || a == .ident x && [.sym "=", .ident "as"].contains b
  let renamed := (pairs.zip (toks.drop 2)).filterMap fun
    | ((.ident x, .ident "as"), .ident y) => if placedAsserts.contains x then some y else none
    | _ => none
  (if imported then placedAsserts.filter (!own ·) ++ renamed else [], modules)

/-- Whether a call in the tokens `toks` of a program that names `std.testing` gives a place. -/
def givesPlaces (toks : List Token) : Bool :=
  toks.any (·.tok == .ident "testing") && toks.any (·.tok == .ident "location")

/-- The number of tokens from an opening bracket to its closing one, both counted, when
the tokens start with one of the kind `opening`. -/
def closingAt (opening : String) (toks : List Tok) : Option Nat := do
  guard (toks.head? == some (.sym opening))
  let rec go (n depth : Nat) : List Tok → Option Nat
    | [] => none
    | t :: ts =>
      let depth := if [.sym "(", .sym "[", .sym "{"].contains t then depth + 1
        else if [.sym ")", .sym "]", .sym "}"].contains t then depth - 1 else depth
      if depth == 0 then some (n + 1) else go (n + 1) depth ts
  go 0 0 toks

/-- The tokens `toks` of the text `source`, with its place as the last argument of each
call of one of `placedAsserts`. A call that has it already, in the text of a printed program,
stays as it is. -/
def placeAsserts (source : String) (toks : List Token) : List Token :=
  if !toks.any (·.tok == .ident "testing") then toks else
  let all := (toks.map (·.tok)).toArray
  let (names, modules) := assertNames all.toList
  let openings := openingPlaces source
  let columnOf (i : Nat) (line : Nat) : Option Nat := do
    let columns := (openings.filter (·.1 == line)).map (·.2)
    let on := (List.range all.size).filter fun j => all[j]? == some (.sym "(") && (toks[j]?).any (·.line == line)
    guard (columns.length == on.length)
    columns[on.idxOf i]?
  let placed (i : Nat) : Option (Nat × List Token) := do
    let .ident x ← all[i]? | none
    let before (k : Nat) : Tok := if i < k then .newline else all.getD (i - k) .newline
    guard (if before 1 == .sym "." then placedAsserts.contains x && modules.any (before 2 == .ident ·) else names.contains x)
    let rest (j : Nat) := (all.extract j all.size).toList
    let opening := i + 1 + (closingAt "[" (rest (i + 1))).getD 0
    let length ← closingAt "(" (rest opening)
    let args := ((rest opening).take length).drop 1
    guard !(args.contains (.ident placeKeyword))
    let line ← (toks[opening]?).map (·.line)
    let column ← columnOf opening line
    let comma := if args.length < 2 || args[args.length - 2]? == some (.sym ",") then [] else [Tok.sym ","]
    pure (opening + length - 1, (comma ++ [Tok.ident placeKeyword, Tok.sym "=", Tok.str s!"{line}:{column}"]).map (⟨·, line⟩))
  let added := (List.range all.size).filterMap placed
  if added.isEmpty then toks else
  toks.zipIdx.flatMap fun (t, i) => (added.lookup i).getD [] ++ [t]

end MojoGrimoire.Parse
