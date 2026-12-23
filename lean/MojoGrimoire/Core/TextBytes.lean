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

end MojoGrimoire.Core
