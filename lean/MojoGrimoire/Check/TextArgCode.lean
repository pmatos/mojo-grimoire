import MojoGrimoire.Core.TextView

/-!
The codes of the types of the arguments that `join` and `format` write, which
the name of a call of one of them holds (#238).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The code of a type `t` that a writer of text takes (`join`,
`format`): a number, a `Bool`, text, a struct of the program, and a
list or an array of one of these, or a view of one. A literal type is written as a
String. The code names the type in the callee, as `byte_length$N` names
a stride, so that every pass reads the same signature. -/
def textArgCode : Ty → Option String
  | .num t => some ("N" ++ t.key ++ ";")
  | .bool => some "b"
  | .string | .str _ | .struct "StaticString[]" | .listIter (.struct "$text") _ => some "s"
  | .struct s => some ("S" ++ s ++ ";")
  | .list (.listIter (.struct "$text") _) => some "Lv"
  | .list (.struct s) => some ("LS" ++ s ++ ";")
  | .list u => (textArgCode u).map ("L" ++ ·)
  | .array u n => (textArgCode u).map (s!"A{n}," ++ ·)
  | .listIter u (.view _) => (textArgCode u).map ("W" ++ ·)
  | _ => none

/-- The type whose code starts the characters `cs`, and the characters
after it, given `fuel` steps, as many as `cs` has characters. -/
def decodeTextArg : Nat → List Char → Option (Ty × List Char)
  | 0, _ => none
  | _ + 1, 'N' :: r => match r.dropWhile (· != ';') with
    | ';' :: rest => (NumTy.ofKey? (String.ofList (r.takeWhile (· != ';')))).map (.num ·, rest)
    | _ => none
  | _ + 1, 'b' :: r => some (.bool, r)
  | _ + 1, 's' :: r => some (.string, r)
  | _ + 1, 'v' :: r => some (textSpan, r)
  | _ + 1, 'S' :: r => match r.dropWhile (· != ';') with
    | ';' :: rest => some (.struct (String.ofList (r.takeWhile (· != ';'))), rest)
    | _ => none
  | n + 1, 'L' :: r => (decodeTextArg n r).map fun (u, rest) => (.list u, rest)
  | n + 1, 'W' :: r => (decodeTextArg n r).map fun (u, rest) => (.listIter u (.view .reading), rest)
  | n + 1, 'A' :: r => match r.dropWhile Char.isDigit with
    | ',' :: rest => do
      let k ← (String.ofList (r.takeWhile Char.isDigit)).toNat?
      let (u, rest) ← decodeTextArg n rest
      pure (.array u k, rest)
    | _ => none
  | _, _ => none

/-- The type of the code `code`, when it is one (`textArgCode`). -/
def textArgOfCode (code : String) : Option Ty := do
  let (t, []) ← decodeTextArg code.length code.toList | none
  pure t

end MojoGrimoire.Check
