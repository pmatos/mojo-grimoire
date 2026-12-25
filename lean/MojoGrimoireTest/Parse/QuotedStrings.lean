import MojoGrimoire.Parse.Subset
import MojoGrimoire.Print.Source
import MojoGrimoire.Interp.Run

/-!
The four string delimiters and escape sequences (#1009). The accepted
cases must also survive printing as source and reading it back. The
line of a diagnostic counts physical lines, even inside a literal.
-/

namespace MojoGrimoireTest.Parse.QuotedStrings

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def prints (source : String) (lines : List String) : Bool :=
  match parseSubset source with
  | .ok prog => prog.roundTrips && run prog 100000 == .finished lines
  | .error _ => false

private def mainWith (s : String) := "def main():\n    " ++ s

#guard prints (mainWith "print('a')") ["a"]
#guard prints (mainWith "'Doc.'") []
#guard prints "struct S:\n    'Doc.'\n    var x: Int\ndef main():\n    print(1)" ["1"]
#guard prints r#"struct S:
    '''Struct.'''
    var x: Int
    'Field.'
    def f(self):
        'Method.'
        pass
def main():
    '''Function.'''
    print('ok')"# ["ok"]

#guard prints (mainWith r#"print('a\'b', 'a\"b', 'a"b', '\\', 'ends"', '"""')"#)
  ["a'b a\"b a\"b \\ ends\" \"\"\""]
#guard prints (mainWith r#"print('''a\'''b''', '''ends\'''', '''ends"''')"#)
  ["a'''b ends' ends\""]
#guard prints (mainWith r#"print('', '''''', "", """""")"#) ["   "]
#guard prints (mainWith r#"print('''a b
# keep
  c''', '''triple " and """ here''', """'''""")"#)
  ["a b", "# keep", "  c triple \" and \"\"\" here '''"]
#guard prints (mainWith r#"print('one\
  two', """a\
  b""")"#) ["one  two a  b"]
#guard prints (mainWith r#"print('a\tb', 'x\ny', "a\'b", '''c\nd''', '\\n')"#)
  ["a\tb x", "y a'b c", "d \\n"]
#guard prints (mainWith r#"print('\a\b\f\r\t\v', '\0001', '\101\77', '\xE9\u00E9\U0001F680')"#)
  ["\x07\x08\x0c\r\t\x0b \x001 A? éé🚀"]

#guard prints (mainWith "print('a\\\r\n   b')") ["a   b"]
#guard prints (mainWith "print('''a\r\nb''')") ["a\r", "b"]
#guard prints (mainWith r#"print('\1234\0789', '\777', '\xC3\xA9')"#) ["S4\x0789 ǿ Ã©"]

#guard prints (mainWith r#"print('''# one

two''', '#' # tail
          , 'three')"#) ["# one", "", "two # three"]

private def syntaxErr (s : String) (n : Nat) (msg : String) : Bool :=
  match parseSubset (mainWith s) with
  | .error (.syntax e) => e == ⟨n, msg⟩
  | _ => false

#guard syntaxErr "print('a\")" 2 "unterminated string"
#guard syntaxErr "print('''a\nb\"\"\")" 2 "unterminated string"
#guard syntaxErr "print('''a\nb''', 'c)" 3 "unterminated string"
#guard syntaxErr r#"print('\q')"# 2 "invalid escape sequence"
#guard syntaxErr r#"print("\xA")"# 2 "invalid hex escape sequence: exactly two hex digits needed"
#guard syntaxErr r#"print('\u123')"# 2
  "invalid unicode escape sequence: \\u requires exactly four hex digits"
#guard syntaxErr r#"print('\U00110000')"# 2
  "unicode escape sequence out of range: value must not exceed U+10FFFF"

#guard syntaxErr "print('''a\nb\\q''')" 3 "invalid escape sequence"
#guard syntaxErr r#"print('\U1234')"# 2
  "invalid unicode escape sequence: \\U requires exactly eight hex digits"
#guard syntaxErr r#"print('\uD800')"# 2
  ("unicode escape sequences do not support surrogate code points " ++
   "(U+D800 to U+DFFF); use '\\U' with the full code point (not a UTF-16 surrogate pair)")

-- An unclosed string wins over any bad escape. Among bad escapes in
-- a closed string the last wins. A bad hex escape names the opening line.
#guard syntaxErr r#"print('\q)"# 2 "unterminated string"
#guard syntaxErr "print('''\\q\nx)" 2 "unterminated string"
#guard syntaxErr r#"print('\uD800\q')"# 2 "invalid escape sequence"
#guard syntaxErr "print('''\\q\nx\\u''')" 3
  "invalid unicode escape sequence: \\u requires exactly four hex digits"
#guard syntaxErr "print('''ok\nx\\xZZ''')" 2
  "invalid hex escape sequence: exactly two hex digits needed"

private def outside (s : String) (n : Nat) : Bool :=
  match parseSubset (mainWith s) with
  | .error e => e == .outside ⟨n, outsideStringMember "resize"⟩
  | _ => false

private def rejects (s : String) (e : CheckError) : Bool :=
  match parseSubset (mainWith s) with
  | .ok prog => run prog 100000 == .rejected ⟨"main", e⟩
  | .error _ => false

-- Literals are values anywhere (#238).
#guard prints (mainWith "var x = 'a'") []
#guard prints (mainWith "print('\\n'); var x = '''b'''") ["", ""]
#guard outside "print('''a\nb'''); var x = String(1).resize(2)" 3
#guard outside "print('a\\\nb'); var x = String(1).resize(2)" 3

-- A run of adjacent literals is one expression (#1205).
#guard prints (mainWith r#"print("a" "b")"#) ["ab"]
#guard prints (mainWith "print('a' 'b', 'a''b')") ["ab ab"]
#guard prints (mainWith r#"print('a'"b", ("""a""" 'b'), "c" 'd' "e")"#) ["ab ab cde"]
#guard prints (mainWith r#"print("a", "b", "ab")"#) ["a b ab"]
#guard prints (mainWith "print('a' # a\n'b')") ["ab"]
#guard prints (mainWith "print('a', # a\n'b')") ["a b"]
#guard prints (mainWith "print('''a\n\nb''' # blank line\n'c' \"d\")") ["a", "", "bcd"]
#guard prints (mainWith r#"print("" '' 'a' '' "", '' "", "x" "y")"#) ["a  xy"]
#guard prints (mainWith r#"print('\1' '23', '\x61' 'b', '\\' 'n', '\u00E9' '\U0001F680')"#)
  ["\x0123 ab \\n é🚀"]
#guard prints (mainWith r#"print('"'"'"'"' "'" "'" "'", '# ' 'and' ' #')"#) ["\"'\"''' # and #"]
#guard syntaxErr r#"print(("a") "b")"# 2 "expected `)`"
#guard syntaxErr r#"print('\xA' 'B')"# 2 "invalid hex escape sequence: exactly two hex digits needed"
#guard syntaxErr r#"print("a" '\q')"# 2 "invalid escape sequence"

-- A docstring is a single token. A run in a statement is a value.
#guard prints (mainWith "'Doc.'\n    print('a' 'b')\n    print('c' 'd')") ["ab", "cd"]
#guard prints (mainWith "'a'\n    'b'\n    print(1)") ["1"]
#guard prints (mainWith "'a' 'b'\n    print(1)") ["1"]
#guard prints (mainWith "var s = 'a' 'b'") []
#guard rejects "var print = 1\n    print('a' 'b')" (.missingMethod .int "__call__")

private def bareStrings (body : String) (line : Nat) : Bool :=
  match parseSubset ("struct S:\n    " ++ body ++ "\ndef main():\n    print(1)") with
  | .error (.syntax e) => e == ⟨line, "bare expressions must not appear within structs"⟩
  | _ => false

#guard bareStrings "'a' 'b'\n    var x: Int" 2
#guard bareStrings "var x: Int\n    'a' 'b'" 3

end MojoGrimoireTest.Parse.QuotedStrings
