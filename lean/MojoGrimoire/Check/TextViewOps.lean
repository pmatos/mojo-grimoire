import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.Program
import MojoGrimoire.Core.TextView

/-!
The operations on a text that give a view of it (#1820): what is left once
some characters at its ends are gone, the part that a subscript names, and
the bytes that it is made of. None copies any text.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a subscript counts: the bytes of a text, its codepoints or its
grapheme clusters. -/
inductive TextUnit where
  | byte
  | codepoint
  | grapheme
  deriving BEq

/-- The keyword that names the unit in a subscript. -/
def TextUnit.name : TextUnit → Name
  | .byte => "byte"
  | .codepoint => "codepoint"
  | .grapheme => "grapheme"

/-- The unit of the keyword `x`. -/
def TextUnit.ofName (x : Name) : Option TextUnit :=
  [.byte, .codepoint, .grapheme].find? (·.name == x)

/-- A bound of a slice of a text: not written, an integer, a value of the
type `None`, an `Optional[Int]`, or a value of a type that is no bound. -/
inductive TextBound where
  | absent
  | given
  | none
  | optional
  | unfit
  deriving BEq

/-- The letter that stands for a bound in the name of a slice. -/
def TextBound.mark : TextBound → Char
  | .absent => '-'
  | .given => 'i'
  | .none => 'n'
  | .optional => 'o'
  | .unfit => 'x'

/-- The bound of the letter `c` (`TextBound.mark`). -/
def TextBound.ofMark (c : Char) : Option TextBound :=
  [.absent, .given, .none, .optional, .unfit].find? (·.mark == c)

/-- The parameter named `x` that takes the bound, when it is written. -/
def TextBound.param (x : Name) : TextBound → List Param
  | .absent => []
  | .given => [⟨.read, x, .int⟩]
  | .none | .unfit => [⟨.read, x, .noneType⟩]
  | .optional => [⟨.read, x, .struct (optionalName "Int")⟩]

/-- An operation that gives a view of a text: of all of it; of what is left
without the whitespace, or without the characters of an argument when
`chars`, at its `left` end, its `right` end or both; without a prefix, or a
suffix when `suffix`; the one part at a position; the part between two
positions; the view of its bytes; and the text that a view of bytes spells,
which `checked` bytes that spell none make an error. -/
inductive ViewOp where
  | whole
  | strip (left right chars : Bool)
  | remove (suffix : Bool)
  | item (unit : TextUnit)
  | slice (unit : TextUnit) (start stop : TextBound)
  | bytes
  | decode (checked : Bool)
  deriving BEq

/-- The name of the operation that gives a view of a whole text, which no
program can write. -/
def wholeText : Name := "$view"

/-- The name of a method that strips the characters of its argument, which
is `m` with no argument. -/
def stripChars (m : Name) : Name := m ++ "$chars"

/-- The name of the subscript of one `unit`. -/
def textItemMethod (unit : TextUnit) : Name := unit.name ++ "$at"

/-- The name of the slice of `unit`s with the bounds `start` and `stop`. -/
def textSliceMethod (unit : TextUnit) (start stop : TextBound) : Name :=
  unit.name ++ "$" ++ String.ofList [start.mark, stop.mark]

/-- The keywords of the initializers of a text that take the bytes that spell
it (`TextOp.decode`, `ViewOp.decode`). -/
def decodeKeywords : List Name := ["unsafe_from_utf8", "from_utf8"]

/-- The name of the operation that makes a view of the text that bytes spell,
given for the keyword `x` (`decodeKeywords`). -/
def shownBytes (x : Name) : Name := "$span_" ++ x

/-- The operation of the method name `m`. -/
def ViewOp.ofMethod (m : Name) : Option ViewOp :=
  match m with
  | "$view" => some .whole
  | "strip" => some (.strip true true false)
  | "lstrip" => some (.strip true false false)
  | "rstrip" => some (.strip false true false)
  | "strip$chars" => some (.strip true true true)
  | "lstrip$chars" => some (.strip true false true)
  | "rstrip$chars" => some (.strip false true true)
  | "removeprefix" => some (.remove false)
  | "removesuffix" => some (.remove true)
  | "as_bytes" => some .bytes
  | "$span_unsafe_from_utf8" => some (.decode false)
  | "$span_from_utf8" => some (.decode true)
  | m => do
    let [x, how] := m.splitOn "$" | none
    let unit ← TextUnit.ofName x
    if how == "at" then return .item unit
    let [a, b] := how.toList | none
    return .slice unit (← TextBound.ofMark a) (← TextBound.ofMark b)

/-- The parameters of the operation after the text. -/
def ViewOp.params : ViewOp → List Param
  | .whole | .bytes | .decode _ => []
  | .strip _ _ chars => if chars then [⟨.read, "chars", .string⟩] else []
  | .remove suffix => [⟨.read, if suffix then "suffix" else "prefix", .string⟩]
  | .item _ => [⟨.read, "idx", .int⟩]
  | .slice _ start stop => start.param "start" ++ stop.param "end"

/-- The type of the view that the operation gives. -/
def ViewOp.result : ViewOp → Ty
  | .bytes => byteSpan
  | _ => textSpan

/-- The name of the method that the operation is one of several forms of. -/
def ViewOp.overloaded : ViewOp → Option Name
  | .strip true false _ => some "lstrip"
  | .strip false true _ => some "rstrip"
  | .strip .. => some "strip"
  | .item _ | .slice .. => some "__getitem__"
  | _ => none

/-- The callee `f` of an operation on a text with those of its arguments, the
receiver first, that are views of one in its name: `String.find&0` is the
`find` of a view (`viewedArgs`). -/
def viewedCallee (f : Name) (views : List Nat) : Name :=
  if views.isEmpty then f else f ++ "&" ++ ",".intercalate (views.map toString)

/-- The callee and the numbers of the arguments that `viewedCallee` joins. -/
def viewedArgs (f : Name) : Name × List Nat :=
  match f.splitOn "&" with
  | [g, ks] => (g, (ks.splitOn ",").filterMap (·.toNat?))
  | _ => (f, [])

end MojoGrimoire.Check
