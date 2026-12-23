import MojoGrimoire.Core.Graphemes
import MojoGrimoire.Core.TextNumbers

/-!
The parts of a text that its methods and subscripts give (#1820). A position
is checked and never adjusted: one before the start, past the end or inside
a codepoint names no part.
-/

namespace MojoGrimoire.Core

/-- The characters `cs` before and after their first `n` bytes, if a
character ends there. -/
def splitBytes : List Char → Nat → Option (List Char × List Char)
  | cs, 0 => some ([], cs)
  | [], _ + 1 => none
  | c :: cs, n + 1 =>
    if c.utf8Size ≤ n + 1 then (splitBytes cs (n + 1 - c.utf8Size)).map fun (a, b) => (c :: a, b)
    else none

/-- The parts `ps` of a text before and after the position `n`, counted in
`ps`. -/
def splitParts {α : Type} (ps : List α) (n : Nat) : Option (List α × List α) :=
  if n ≤ ps.length then some (ps.take n, ps.drop n) else none

/-- The one part of `text` that starts at the position `i`, where `split`
cuts the parts `ps` of `text` in two. -/
def textItem {α : Type} (ps : List α) (split : List α → Nat → Option (List α × List α)) (i : Int) : Option α := do
  guard (0 ≤ i)
  let (_, rest) ← split ps i.toNat
  rest.head?

/-- The parts from the position `start` up to `stop`, the first position
and the end when they are not given. -/
def textSlice {α : Type} (ps : List α) (split : List α → Nat → Option (List α × List α))
    (start stop : Option Int) : Option (List α) := do
  let a := start.getD 0
  guard (0 ≤ a)
  let (_, rest) ← split ps a.toNat
  let some b := stop | return rest
  guard (a ≤ b)
  let (part, _) ← split rest (b - a).toNat
  return part

/-- What is left of `text` without the characters at its `left` end and at
its `right` end that `gone` holds for. -/
def textStrip (gone : Char → Bool) (left right : Bool) (text : String) : String :=
  let cs := if left then text.toList.dropWhile gone else text.toList
  String.ofList (if right then (cs.reverse.dropWhile gone).reverse else cs)

/-- What is left of `text` without `affix` at its start, or at its end when
`suffix`, once. -/
def textRemove (suffix : Bool) (affix text : String) : String :=
  let (cs, word) := (text.toList, affix.toList)
  if suffix then
    if word.isSuffixOf cs then String.ofList (cs.take (cs.length - word.length)) else text
  else if word.isPrefixOf cs then String.ofList (cs.drop word.length) else text

end MojoGrimoire.Core
