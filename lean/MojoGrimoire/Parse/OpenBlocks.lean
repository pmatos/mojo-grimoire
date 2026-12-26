import MojoGrimoire.Parse.Lexer

/-!
The blocks that are open where a statement starts (#1600).

A statement belongs to the block with its column, and ends every block of a
greater one. The cases of a `match` need not stand at one column: each may stand
less deep than the one before it, down to the column of the `match`.
-/

namespace MojoGrimoire.Parse

/-- A block that is open: its column, the column of its header, whether it
holds the members of a type, or the cases of a `match`, and its `limit`, the column of the innermost
`if`, `try` or declaration around it, or of a branch of one. The compiler
finds where the block of one of these ends before it reads it, so a line that
goes on with a statement in it stands right of the limit. -/
structure OpenBlock where
  column : Nat
  header : Nat
  members : Bool := false
  cases : Bool := false
  limit : Option Nat := none

/-- The open blocks `blocks` at a line at the column `c`, which starts with a `case` or not
(`isCase`). A `case` that is less deep than those before it, and no less than its `match`, sets the
column of the cases. Any other statement at the column of the `match` ends them. -/
def caseColumn (isCase : Bool) (c : Nat) (blocks : List OpenBlock) : List OpenBlock :=
  match blocks.findIdx? fun b => b.cases && b.header ≤ c && c ≤ b.column with
  | some i => blocks.modify i fun b =>
      if isCase then { b with column := c } else if b.header == c then { b with column := c + 1 } else b
  | none => blocks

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

end MojoGrimoire.Parse
