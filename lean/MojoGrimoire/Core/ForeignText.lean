import MojoGrimoire.Core.ForeignNumbers

/-!
What the functions of C on texts and bytes compute (#2086), without the memory
that they read and write. A text is the list of its bytes before the zero byte.
-/

namespace MojoGrimoire.Core

/-- How the bytes `a` and `b` compare: the difference of the first two that
differ, and 0 when there are none. The one that ends first counts as if a zero
byte followed. C promises only the sign. -/
def compareBytes : List UInt8 → List UInt8 → Int
  | [], [] => 0
  | a :: _, [] => a.toNat
  | [], b :: _ => -b.toNat
  | a :: as, b :: bs => if a == b then compareBytes as bs else (a.toNat : Int) - b.toNat

/-- Where `part` stands first in `text`. -/
def findBytes (part : List UInt8) : List UInt8 → Option Nat
  | [] => if part.isEmpty then some 0 else none
  | text@(_ :: rest) => if part.isPrefixOf text then some 0 else (findBytes part rest).map (· + 1)

/-- The test of a character that the function `f` of C makes, one of
`isalpha` and its like, and the number that it gives for one that passes. They
know only the characters of ASCII. -/
def characterTest? (f : String) : Option ((Nat → Bool) × Int) :=
  let digit (c : Nat) := 48 ≤ c && c ≤ 57
  let upper (c : Nat) := 65 ≤ c && c ≤ 90
  let lower (c : Nat) := 97 ≤ c && c ≤ 122
  let letter (c : Nat) := upper c || lower c
  let visible (c : Nat) := 33 ≤ c && c ≤ 126
  match f with
  | "isupper" => some (upper, 256)
  | "islower" => some (lower, 512)
  | "isalpha" => some (letter, 1024)
  | "isdigit" => some (digit, 1)
  | "isxdigit" => some (fun c => digit c || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102), 4096)
  | "isspace" => some (fun c => c == 32 || (9 ≤ c && c ≤ 13), 8192)
  | "isprint" => some (fun c => c == 32 || visible c, 16384)
  | "isgraph" => some (visible, 32768)
  | "isblank" => some (fun c => c == 32 || c == 9, 1)
  | "iscntrl" => some (fun c => c < 32 || c == 127, 2)
  | "ispunct" => some (fun c => visible c && !letter c && !digit c, 4)
  | "isalnum" => some (fun c => letter c || digit c, 8)
  | _ => none

/-- The next word of `text` between bytes of `set`, as `strtok` cuts it: where
it starts, how long it is, and whether a byte of the set follows. -/
def nextWord (set text : List UInt8) : Option (Nat × Nat × Bool) :=
  let skipped := (text.takeWhile (set.contains ·)).length
  let word := (text.drop skipped).takeWhile (!set.contains ·)
  if word.isEmpty then none else some (skipped, word.length, skipped + word.length < text.length)

end MojoGrimoire.Core
