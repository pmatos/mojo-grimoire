import MojoGrimoire.Parse.Cut
import MojoGrimoire.Check.TypePhase

/-!
The first error of a program with a syntax error (#1600): the compiler checks
the types of each statement before it reads the next, so a type error that
stands before the first syntax error (`cutFile`) is the one
it reports. An error that needs a whole function, such as a use of a value
that has none, comes after all of these.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the rejection `r` of the file `ps`, cut at the error `f`, is found
before this: any but that of a method after it, which nothing before it
calls. -/
def foundBefore (ps : List FilePiece) (f : FirstSyntax) (r : Rejection) : Bool :=
  let late := (pieceOrder ps).filterMap fun (k, p) =>
    if f.key.before k && k.member.isSome then
      (ps[k.item]?).map fun item => (item.name ++ "." ++ p.name, p.name) else none
  let before := (pieceOrder ps).flatMap fun (k, p) =>
    if k.before f.key || k == f.key then namesIn (p.head ++ p.body) else []
  !late.any fun (whole, name) => whole == r.decl && !before.contains name

/-- The first type error of the program of the tokens `ts`, if it is in the
subset. -/
def typeError (ts : List Token) : Option Rejection := do
  let (raw, bodies, declared) ← (parseTokens ts).toOption
  if let some line := comptimeLine raw ts then
    return ← Comptime.declaredTypeError (comptimeOutside line) raw
  let prog ← (subsetProgram ts raw bodies declared).toOption
  match checkTypes prog false with
  | .error r => some r
  | .ok _ => none

/-- The first error of the program of the tokens `ts`, whose parser found the
syntax error `e`: a type error that comes before the first syntax error, or
this. A construct outside the subset before it leaves it the first. -/
def firstError (ts : List Token) (e : SyntaxError) : ReadError :=
  match cutFile ts with
  | none => .syntax e
  | some (ps, f) => match (typeError (fileTokens ps)).filter (foundBefore ps f) with
    | some r => .rejected r
    | none => .syntax f.error

/-- Reads the text of a `.mojo` file as `parseSubset` does,
and gives the first error in the compiler's order (`firstError`). An error at
file scope comes before all others. -/
def readProgram (source : String) : Except ReadError Program :=
  let lexed := lexAll source
  match firstFileError lexed with
  | some e => .error (.syntax e)
  | none => match parseSubset source with
    | .error (.syntax e) => .error (firstError lexed.tokens e)
    | result => result

end MojoGrimoire.Parse
