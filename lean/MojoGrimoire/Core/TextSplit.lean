import MojoGrimoire.Core.TextSearch

/-!
The pieces that `split` and `splitlines` cut a text into (#1820). A limit is
the number of cuts that may still be made; none is no limit.
-/

namespace MojoGrimoire.Core

/-- One cut less than the limit `max`. -/
def lessCut (max : Option Nat) : Option Nat := max.map (· - 1)

/-- The pieces of `cs` between the occurrences of `word`, which is not
empty, found from the left without overlap. `piece` holds the characters of
the piece under way, the last one first, and `skip` counts the characters of
an occurrence still to pass. -/
def splitAt (word : List Char) (max : Option Nat) (skip : Nat) (piece : List Char) :
    List Char → List String
  | [] => [String.ofList piece.reverse]
  | c :: cs =>
    if skip > 0 then splitAt word max (skip - 1) piece cs
    else if max != some 0 && word.isPrefixOf (c :: cs) then
      String.ofList piece.reverse :: splitAt word (lessCut max) (word.length - 1) [] cs
    else splitAt word max 0 (c :: piece) cs

/-- `text.split(sep, max)`. The empty separator cuts around every codepoint,
whatever the limit. -/
def textSplit (sep : String) (max : Option Nat) (text : String) : List String :=
  if sep.isEmpty then "" :: text.toList.map String.singleton ++ [""]
  else splitAt sep.toList max 0 [] text.toList

/-- The pieces of `cs` between runs of whitespace. `piece` is the one under
way, as for `splitAt`, and none between two pieces. -/
def splitRuns (max : Option Nat) (piece : Option (List Char)) : List Char → List String
  | [] => (piece.map fun p => String.ofList p.reverse).toList
  | c :: cs =>
    match piece with
    | none =>
      if wideSpace c then splitRuns max none cs
      else if max == some 0 then [String.ofList (c :: cs)]
      else splitRuns max (some [c]) cs
    | some p =>
      if wideSpace c then String.ofList p.reverse :: splitRuns (lessCut max) none cs
      else splitRuns max (some (c :: p)) cs

/-- `text.split(maxsplit=max)`: the pieces between runs of whitespace, none of
them empty. After the last cut the rest is one piece, with the whitespace at
its end. -/
def textSplitSpace (max : Option Nat) (text : String) : List String :=
  splitRuns max none text.toList

/-- The lines of `cs`, each with the characters that end it when `keep`. The
two characters `\r\n` end a line together. An end of line at the end begins no
new line. -/
def splitEnds (keep : Bool) (line : List Char) : List Char → List String
  | [] => if line.isEmpty then [] else [String.ofList line.reverse]
  | '\r' :: '\n' :: cs =>
    String.ofList (if keep then '\n' :: '\r' :: line else line).reverse :: splitEnds keep [] cs
  | c :: cs =>
    if endsLine c then String.ofList (if keep then c :: line else line).reverse :: splitEnds keep [] cs
    else splitEnds keep (c :: line) cs

/-- `text.splitlines(keep)`. -/
def textLines (keep : Bool) (text : String) : List String := splitEnds keep [] text.toList

end MojoGrimoire.Core
