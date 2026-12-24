import MojoGrimoire.Core.TextParts

/-!
The pieces in which a number is written (#2056).

A value writes itself to a writer in pieces, each one call of the writer's
`write_string`. A `String` joins them, so that only a writer that a program
declares can tell them apart. A text and a truth value are one piece each. The
digits of a floating-point number are written one by one.
-/

namespace MojoGrimoire.Core

/-- The pieces of the digits `ds` of a number, one by one, each after an empty
one. -/
def digitPieces (ds : List Char) : List String := ds.flatMap fun d => ["", d.toString]

/-- The pieces of the exponent `text`, its sign first. One below zero of one
digit has a zero before it. -/
def exponentPieces : List Char → List String
  | '-' :: '0' :: ds => "e-" :: "0" :: digitPieces ds
  | sign :: ds => ("e" ++ sign.toString) :: digitPieces ds
  | [] => []

/-- The pieces of a floating-point number whose text without its sign is
`text`: with an exponent; below one, where the zeros after the point are
pieces of their own past the first place; or from one up, where the zeros at
the end of a whole number stand for no digit. -/
def unsignedFloatPieces (text : String) : List String :=
  match text.splitOn "e" with
  | [digits, exponent] =>
    let digits := match digits.splitOn "." with
      | [d, ds] => digitPieces d.toList ++ "." :: digitPieces ds.toList
      | _ => digitPieces digits.toList
    digits ++ exponentPieces exponent.toList
  | _ => match text.splitOn "." with
    | ["0", "0"] => ["0.0"]
    | ["0", ds] =>
      let zeros := ds.toList.takeWhile (· == '0')
      let rest := digitPieces (ds.toList.drop zeros.length)
      if zeros.isEmpty then "0" :: "." :: rest else "0." :: zeros.map toString ++ rest
    | [ds, "0"] =>
      let pads := ds.toList.reverse.takeWhile (· == '0')
      digitPieces (ds.toList.take (ds.length - pads.length)) ++ pads.map toString ++ [".0"]
    | [ds, rest] => digitPieces ds.toList ++ "." :: digitPieces rest.toList
    | _ => [text]

/-- The pieces of the number whose text is `text`. An infinity and what is no
number are one piece, and so is a truth value. -/
def numberPieces (text : String) : List String :=
  if text.endsWith "inf" || ["nan", "True", "False"].contains text then [text] else
  let (sign, digits) := if text.startsWith "-" then (["-"], (text.drop 1).toString) else ([], text)
  sign ++ if digits.contains '.' || digits.contains 'e' then unsignedFloatPieces digits
    else ["", digits]

end MojoGrimoire.Core
