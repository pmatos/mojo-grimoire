import MojoGrimoire.Parse.Cut
import MojoGrimoire.Check.FirstError

/-!
The first error of a program with a syntax error (#1600): the compiler checks
the types of each statement before it reads the next, so a type error that
stands before the first syntax error (`cutFile`) is the one
it reports. An error that needs a whole function, such as a use of a value
that has none, comes after all of these.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The first type error of the program of the tokens `ts`, if it is in the
subset, where `mark` marks the names of other files and `modules` names the
modules. -/
def typeError (mark : String) (modules : List String) (ts : List Token) : Option Rejection := do
  let (raw, bodies, declared) ← (parseTokens ts).toOption
  let raw := { raw with mark, modules }
  let (whole, _, library) := withLibrary ts raw bodies
  match withCases whole with
  | .error r => return r
  | .ok whole => if let some line := comptimeLine whole declared ts then
    return ← Comptime.declaredTypeError (comptimeOutside line library) (withBuildSources ts whole)
  let prog ← (subsetProgram ts raw bodies declared).toOption
  match checkDecls prog false with
  | .error r => some r
  | .ok _ => none

/-- The syntax error of `f` whose name is unknown in the rejection `r`. -/
def FirstSyntax.named (f : FirstSyntax) (r : Rejection) : Option SyntaxError :=
  match r.error with
  | .unknownVariable x | .unknownStruct x | .traitConformance _ x =>
    f.errors.reverse.zipIdx.findSome? fun (e, n) => if x == syntaxName n then some e else none
  | _ => none

/-- The first error of the program of the tokens `ts`, whose parser found the
syntax error `e`: the first error of the types of the file with a name in the
place of each syntax error (`cutFile`). Where this is one of these names, it is
the error of the name. A name that is declared or known everywhere is not
unknown: its use as a value is outside the subset. When the program is outside the subset, it is the syntax
error that is the first in the order of the pieces. -/
def firstError (mark : String) (modules : List String) (ts : List Token) (e : SyntaxError) : ReadError :=
  match cutFile mark ts with
  | none => e.read
  | some (ps, f) => match typeError mark modules (fileTokens ps) with
    | some r => match f.named r with
      | some e => e.read
      | none => match r.error with
        | .unknownVariable x =>
          if (preludeNames.contains x || ps.any (·.name == x)) then f.error.read else .rejected r
        | _ => .rejected r
    | none => f.error.read

/-- Parses the tokens `ts` into a program of the subset, or gives the first error in the
compiler's order (`firstError`), where `mark` marks the names of other files and `modules`
names the modules. -/
def readTokens (mark : String) (modules : List String) (ts : List Token) : Except ReadError Program := do
  let (raw, bodies, declared) ← (parseTokens ts).mapError (firstError mark modules ts)
  subsetProgram ts { raw with mark, modules } bodies declared

/-- Reads the text of a `.mojo` file as `parseSubset` does,
and gives the first error in the compiler's order (`firstError`). An error at
file scope comes before all others. -/
def readProgram (source : String) (module : Option String := none) : Except ReadError Program :=
  let lexed := lexAll source
  match firstFileError lexed with
  | some e => .error e.read
  | none => match parseSubset source module with
    | .error (.syntax e) => .error (firstError "" module.toList lexed.tokens e)
    | result => result

end MojoGrimoire.Parse
