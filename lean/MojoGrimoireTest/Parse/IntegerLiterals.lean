import MojoGrimoire.Parse.Subset
import MojoGrimoire.Print.Source

/-!
Integer literal spellings (#1331). The natural number survives lexing
and printing without narrowing. The pin's first errors are recorded in
docs/decisions/conformance-parse-rejections.md.
-/

namespace MojoGrimoireTest.Parse.IntegerLiterals

open MojoGrimoire.Core MojoGrimoire.Parse

/-- All the tokens on a single complete line. -/
private def tokens (text : String) (expected : List Tok) : Bool :=
  match lexLine 1 text.toList 0 none with
  | .ok (ts, 0, none) => ts.map (·.tok) == expected
  | _ => false

private def mainWith (arg : String) : String := "def main():\n    print(" ++ arg ++ ")\n"

private def syntaxAt (source : String) (line : Nat) : Bool :=
  match parseSubset source with
  | .error (.syntax e) => e.line == line
  | _ => false

-- A decimal zero extends through zeros and separators only. A nonzero
-- digit right after the first zero is a lexical error.
#guard tokens "123_456 1__2_3_ 00 0_ 0__0_" [.int 123456, .int 123, .int 0, .int 0, .int 0]
#guard tokens "007 0_1 000_1" [.int 0, .int 7, .int 0, .int 1, .int 0, .int 1]

-- Hex digits include e and E. A minus sign or plus sign is a separate
-- token. In `0x1and` the `a` is a hex digit, so the name starts after it.
#guard tokens "-0x1e+0Xf_F-0o__7_0_*0B1__0_"
  [.sym "-", .int 30, .sym "+", .int 255, .sym "-", .int 56, .sym "*", .int 2]
#guard tokens "0b102 0o78 0xffz 0x1and 0b1and 1_and"
  [.int 2, .int 2, .int 7, .int 8, .int 255, .ident "z", .int 26, .ident ("and".drop 1).toString,
   .int 1, .ident "and", .int 1, .ident "and"]
#guard tokens "0x1_0000_0000_0000_0000_0000_0000_0000_01af"
  [.int 340282366920938463463374607431768211887]

-- The raw printer uses decimal numerals. It preserves the exact value,
-- the sign, names containing digits, and the dot after a subscript.
private def printsAs (source decimal : String) : Bool :=
  match parseRaw (mainWith source) with
  | .ok prog => prog.roundTrips && prog.print == mainWith decimal
  | .error _ => false

#guard printsAs "0__, 0__0_0, 0x001, 0O_1_0, -0b11, 0XfF"
  "0, 0, 1, 8, -3, 255"
#guard printsAs "0x1_0000_0000_0000_0001, -0b1_0_1" "18446744073709551617, -5"
#guard printsAs "a0[0x1].copy(), _0b11, 0X1E-2" "a0[1].copy(), _0b11, 30 - 2"
#guard printsAs "0b1and False, 0x1or True, 1_and True" "1 and False, 1 or True, 1 and True"

-- Missing digits after a prefix are errors in the file's text. A digit
-- or name left over after an integer instead fails in this call.
private def earlier := "def earlier():\n    print(1 +)\n\n"

private def rejectsInOrder (lineWithEarlier : Nat) (s : String) : Bool :=
  let source := mainWith s
  syntaxAt source 2 && syntaxAt (earlier ++ source) lineWithEarlier

#guard ["01", "09", "0b", "0B___", "0b2", "0o", "0O__", "0o8", "0or True", "0x", "0X__", "0xg"].all
  (rejectsInOrder 5)
#guard ["007", "0_1", "000_1", "0b102", "0o78", "0xffz", "1_2abc", "0_xF", "0x1and True",
    "0x1.2", "0o7.5", "0b1.copy()", "0xff.copy()", "0b1e2", "0o4E2", "0x1j"].all
  (rejectsInOrder 2)

-- A dot immediately after a prefixed number leaves its base letter on
-- the first line. Reading it as a member can shift the error to the next.
#guard ["0xff.copy\n    ()", "0b11.\n    copy()", "0o7.\n    5"].all
  (rejectsInOrder 2)
#guard tokens "0xff.01 0b1e2 0o4E2 0x1j"
  [.int 0, .ident "xff", .decimalPoint, .int 1, .int 0, .ident "b1e2",
   .int 0, .ident "o4E2", .int 0, .ident "x1j"]

-- A dot attached to a decimal number is a decimal point. A space
-- or a closing parenthesis leaves the dot for member access (#206).
#guard ["1_2.copy\n    ()", "1_2.\n    copy()", "00_0.\n    copy()", "1_2.\n    5",
    "123.copy\n    ()", "0.\n    copy()", "123.\n    5"].all (rejectsInOrder 2)
#guard tokens "1_2 .copy() (0xff).copy()"
  [.int 12, .sym ".", .ident "copy", .sym "(", .sym ")",
   .sym "(", .int 255, .sym ")", .sym ".", .ident "copy", .sym "(", .sym ")"]
#guard ["1_2 .\n    5", "(1_2).\n    5", "0xff .\n    5", "name.\n    5"].all (rejectsInOrder 2)

-- Fraction and exponent digits are not standalone integers. Preserve
-- the separate parts and the earlier declaration's error (#1028).
#guard tokens ".01 1e-01 1.E+02"
  [.decimalPoint, .int 1, .int 1, .ident "e", .sym "-", .int 1,
   .int 1, .decimalPoint, .ident "E", .sym "+", .int 2]
#guard [".01", "1.01", "0xff.01", ".0x", "1e-01", "1e+01", "1.01e+02", "1.e-01",
    "1_2E-01", ".01_2e+01", "1E+0x"].all
  fun s => syntaxAt (earlier ++ mainWith s) 2
#guard ["01.1", "01e+1", "e-01", "1e- 01", "0xffe-01", "0b1e-01", "0o1e-01", "0b1.e-01"].all
  fun s => syntaxAt (earlier ++ mainWith s) 5

-- Consume each complete ellipsis before deciding whether the next
-- digit is part of a fraction or starts an integer.
#guard tokens "...0xff ....01"
  [.sym ".", .sym ".", .sym ".", .int 255, .sym ".", .sym ".", .sym ".", .decimalPoint, .int 1]
#guard ["...01", "...0x", "...0b2", "......01", "1....01", "0xff...0x"].all
  fun s => syntaxAt (earlier ++ mainWith s) 5
#guard ["..01", "....01", "1...01", "0xff....0x"].all
  fun s => syntaxAt (earlier ++ mainWith s) 2

end MojoGrimoireTest.Parse.IntegerLiterals
