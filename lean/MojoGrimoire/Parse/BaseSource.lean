import MojoGrimoire.Core.HelperNames

/-!
Bytes as text in Base64 and Base16, `std.base64` (#2511), as declarations in the
language itself. The rule is in `tests/sweep/base64/README.md`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- `b64encode`. Three bytes are four letters of six bits each, and an `=` stands for
each letter that has no byte. The form with a `result` puts the text in its place. Letters
are found with an instruction of the machine, so compile-time code encodes no byte. -/
def base64EncodeSource : String := s!"
def {heldInstruction "b64encode"}():
    pass

def b64encode(input_bytes: ImmSpan[UInt8, _], mut result: String):
    var letters = \"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".as_bytes()
    var text = List[UInt8]()
    for i in range(0, len(input_bytes), 3):
        {heldInstruction "b64encode"}()
        var left = len(input_bytes) - i
        var a = input_bytes[i]
        var b = input_bytes[i + 1] if left > 1 else UInt8(0)
        var c = input_bytes[i + 2] if left > 2 else UInt8(0)
        text.append(letters[Int(a >> 2)])
        text.append(letters[Int((a & 3) << 4 | b >> 4)])
        text.append(letters[Int((b & 15) << 2 | c >> 6)] if left > 1 else UInt8(61))
        text.append(letters[Int(c & 63)] if left > 2 else UInt8(61))
    result = String(unsafe_from_utf8=text)

def b64encode(input_string: StringSpan) -> String:
    var result = String()
    b64encode(input_string.as_bytes(), result)
    return result^

def b64encode(input_bytes: ImmSpan[UInt8, _]) -> String:
    var result = String()
    b64encode(input_bytes, result)
    return result^
"

/-- `b64decode`. White space is left out first, and what is left is read four characters at
a time, all four before any byte of them is given. An `=` counts as six bits that are 0; one
in the third or the fourth place also ends the text, whatever follows. -/
def base64DecodeSource : String := "
def _library64Value(code: UInt8) raises -> UInt8:
    if code >= 65 and code <= 90:
        return code - 65
    if code >= 97 and code <= 122:
        return code - 71
    if code >= 48 and code <= 57:
        return code + 4
    if code == 43:
        return 62
    if code == 47:
        return 63
    if code == 61:
        return 0
    raise Error(String(\"ValueError: Unexpected character '\", chr(Int(code)), \"' encountered\"))

def b64decode(str: StringSpan) raises -> List[UInt8]:
    var codes = List[UInt8]()
    for code in str.as_bytes():
        if code != 32 and (code < 9 or code > 13):
            codes.append(code)
    if len(codes) % 4 != 0:
        raise Error(String(\"ValueError: Input length '\", len(codes), \"' (ignoring whitespace) must be divisible by 4\"))
    var result = List[UInt8]()
    for i in range(0, len(codes), 4):
        var a = _library64Value(codes[i])
        var b = _library64Value(codes[i + 1])
        var c = _library64Value(codes[i + 2])
        var d = _library64Value(codes[i + 3])
        result.append(a << 2 | b >> 4)
        if codes[i + 2] == 61:
            break
        result.append(b << 4 | c >> 2)
        if codes[i + 3] == 61:
            break
        result.append(c << 6 | d)
    return result^
"

/-- `b16encode`: two digits for each byte, those above 9 as capital letters. -/
def base16EncodeSource : String := "
def b16encode(str: StringSpan) -> String:
    var digits = \"0123456789ABCDEF\".as_bytes()
    var text = List[UInt8]()
    for code in str.as_bytes():
        text.append(digits[Int(code >> 4)])
        text.append(digits[Int(code & 15)])
    return String(unsafe_from_utf8=text)
"

/-- `b16decode`, which reads only what `b16encode` writes: no small letter and no white
space. -/
def base16DecodeSource : String := "
def _library16Value(code: UInt8) raises -> UInt8:
    if code >= 48 and code <= 57:
        return code - 48
    if code >= 65 and code <= 70:
        return code - 55
    raise Error(String(\"ValueError: Unexpected character '\", chr(Int(code)), \"' encountered\"))

def b16decode(str: StringSpan) raises -> List[UInt8]:
    var codes = str.as_bytes()
    if len(codes) % 2 != 0:
        raise Error(String(\"ValueError: Input length '\", len(codes), \"' must be divisible by 2\"))
    var result = List[UInt8]()
    for i in range(0, len(codes), 2):
        var high = _library16Value(codes[i])
        var low = _library16Value(codes[i + 1])
        result.append(high << 4 | low)
    return result^
"

/-- The texts of this module by the names that they declare, those of `baseNames`. -/
def baseSources : List (Name × String) :=
  [("b64encode", base64EncodeSource), ("b64decode", base64DecodeSource), ("b16encode", base16EncodeSource),
   ("b16decode", base16DecodeSource)]

end MojoGrimoire.Parse
