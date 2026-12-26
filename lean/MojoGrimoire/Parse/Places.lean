import MojoGrimoire.Parse.Lexer

/-!
The places of the calls `source_location()` (#2079).

The call gives the line and the column of its own `(`. A program is
read as tokens, which do not keep the column, so the two numbers become
arguments of the call here, where the text is at hand. In a constant, and in
the header of a function, where a default value stands, the call has no place:
both numbers are 0.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The function that tells the place of its call. -/
def placeFunction : Name := "source_location"

/-- The columns, from 1 and counted in bytes, of the `(` of each call of `placeFunction` in the line
`s`. -/
def placeColumns (s : String) : List Nat :=
  let rec go (before : Char) (column : Nat) : List Char → List Nat
    | [] => []
    | c :: cs =>
      let rest := go c (column + c.utf8Size) cs
      let word := placeFunction.toList
      if before.isAlphanum || before == '_' || before == '.' || !word.isPrefixOf (c :: cs) then rest else
      let after := (c :: cs).drop word.length
      let blanks := (after.takeWhile (· == ' ')).length
      if (after.drop blanks).head? == some '(' then (column + word.length + blanks) :: rest else rest
  go ' ' 1 s.toList

/-- Where `placeCalls` is in the tokens: the token before; whether the line is a
constant, or up to its `:` the header of a function; the number of brackets
open; and the line of the last call with the number of the calls on it. -/
structure PlaceWalk where
  before : Tok := .newline
  constant : Bool := false
  header : Bool := false
  depth : Nat := 0
  line : Nat := 0
  calls : Nat := 0

/-- The tokens `toks` of the text `source`, with the line and the column of each
call `source_location()` as its arguments, if the file imports the function. -/
def placeCalls (source : String) (toks : List Token) : List Token :=
  let imported := (toks.zip (toks.drop 1)).any fun (a, b) => a.tok == .ident placeFunction && b.tok != .sym "("
  if !imported then toks else
  let lines := (source.splitOn "\n").toArray
  let rec go (w : PlaceWalk) : List Token → List Token
    | f :: o :: c :: ts =>
      let starts := match w.before with
        | .newline | .indent _ | .dedent => true
        | _ => false
      let constant := (w.constant || starts && f.tok == .ident "comptime") && f.tok != .newline
      let depth := if [.sym "(", .sym "[", .sym "{"].contains f.tok then w.depth + 1
        else if [.sym ")", .sym "]", .sym "}"].contains f.tok then w.depth - 1 else w.depth
      let header := (w.header || f.tok == .ident "def") && !(w.depth == 0 && f.tok == .sym ":")
      if f.tok == .ident placeFunction && o.tok == .sym "(" && c.tok == .sym ")" && w.before != .sym "." then
        let k := if w.line == o.line then w.calls else 0
        let column := if constant || header then 0 else ((placeColumns (lines.getD (o.line - 1) ""))[k]?).getD 0
        let args := [Tok.int (if column == 0 then 0 else o.line), .sym ",", .int column].map (⟨·, o.line⟩)
        f :: o :: args ++ c :: go { w with before := .sym ")", line := o.line, calls := k + 1 } ts
      else f :: go { w with before := f.tok, constant, header, depth } (o :: c :: ts)
    | ts => ts
  go {} toks

end MojoGrimoire.Parse
