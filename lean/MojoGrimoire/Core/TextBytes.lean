/-!
The text that bytes spell in UTF-8 (#1820), or the first byte at which they
spell none.
-/

namespace MojoGrimoire.Core

/-- The characters that `bytes` spell from the position `i`, after `text`,
given `n` steps, as many as there are bytes; or the position of the first
byte that starts no character. -/
def decodeFrom (bytes : ByteArray) : Nat → Nat → String → Except Nat String
  | 0, i, text => if i < bytes.size then .error i else .ok text
  | n + 1, i, text =>
    if i < bytes.size then
      match bytes.utf8DecodeChar? i with
      | some c => decodeFrom bytes n (i + c.utf8Size) (text.push c)
      | none => .error i
    else .ok text

/-- The text that `bytes` spell, or the position of the first byte at which
they spell none. -/
def decodeUtf8 (bytes : ByteArray) : Except Nat String :=
  decodeFrom bytes bytes.size 0 ""

/-- The number of bytes from the position `i` of `bytes`, at least one, that
start a character but do not end it: the first byte of one and the bytes after
it that may follow, where no character is spelled. -/
def brokenLength (bytes : ByteArray) (i : Nat) : Nat :=
  let at_ (k : Nat) : Nat := if i + k < bytes.size then (bytes.get! (i + k)).toNat else 0
  let next (k : Nat) := 0x80 ≤ at_ k && at_ k ≤ 0xBF
  let first := at_ 0
  let (low, high) := if first == 0xE0 then (0xA0, 0xBF) else if first == 0xED then (0x80, 0x9F)
    else if first == 0xF0 then (0x90, 0xBF) else if first == 0xF4 then (0x80, 0x8F) else (0x80, 0xBF)
  if first < 0xE0 || 0xF4 < first || at_ 1 < low || high < at_ 1 then 1
  else if first < 0xF0 || !next 2 then 2 else 3

/-- The characters that `bytes` spell from the position `i`, after `text`,
given `n` steps, as many as there are bytes. The mark U+FFFD stands for each
start of a character that does not end (`brokenLength`), and for each byte
that starts none. -/
def decodeLossilyFrom (bytes : ByteArray) : Nat → Nat → String → String
  | 0, _, text => text
  | n + 1, i, text =>
    if i < bytes.size then
      match bytes.utf8DecodeChar? i with
      | some c => decodeLossilyFrom bytes n (i + c.utf8Size) (text.push c)
      | none => decodeLossilyFrom bytes n (i + brokenLength bytes i) (text.push '\uFFFD')
    else text

/-- The text that `bytes` spell, with a mark in the place of what spells
none. -/
def decodeLossily (bytes : ByteArray) : String := decodeLossilyFrom bytes bytes.size 0 ""

end MojoGrimoire.Core
