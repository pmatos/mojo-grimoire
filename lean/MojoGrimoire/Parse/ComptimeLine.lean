import MojoGrimoire.Parse.AppliedMembers
import MojoGrimoire.Parse.AssertPlaces
import MojoGrimoire.Parse.InlineMlir
import MojoGrimoire.Parse.PatternLines
import MojoGrimoire.Parse.Outside
import MojoGrimoire.Parse.OutsidePointers
import MojoGrimoire.Parse.DefaultValues
import MojoGrimoire.Parse.DictLoops
import MojoGrimoire.Parse.OpenTypeLines
import MojoGrimoire.Comptime.Expand

/-!
Where the first code of compile time stands in a program, if it has any.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The line of the first code of compile time, whose tokens are `toks`: a
word `comptime` that names no method, a call of `materialize`, of `conforms_to` or of `rebind`,
a use of `type_of` or of `reflect`, an operation of inline MLIR or the name `mlir_value` (#2505), or else the first declaration of `ds` with a default value that
must be computed (#1689), or the first line when only parameters in brackets
are such code (#1814), open pairs are visited (`visitsOpenPairs`), the program asks for the name of a function or an assert is given a place, that of a vector type with such code in its
brackets, that of a type argument that needs it (`appliedArgumentLine`), or that
of a type as a subject, of a member with no type, of one of an applied type or of braces (`typeSubjectLine`,
`expectedMemberLine`, `appliedMemberLine`, `bracketsLine`, `bareBracesLine`), or that of an index of a tuple that
is computed (`computedIndexLine`). -/
def comptimeLine (prog : Program) (ds : List Declared) (toks : List Token) : Option Nat :=
  let names (t : Tok) : Bool := t == .ident "def" || t == .sym "."
  let calls (t : Tok) : Bool := [.sym "(", .sym "[", .sym "."].contains t
  let before := (.newline : Tok) :: toks.map (·.tok)
  let after := (toks.map (·.tok)).drop 1 ++ [.newline]
  let first := (toks.zip (before.zip after)).find? fun (t, b, a) => !names b &&
    (t.tok == .ident "comptime" || (["materialize", "conforms_to", "rebind", typeOfWord, "reflect", "Reflected"].any (t.tok == .ident ·) && calls a))
  nestedLine 0 false .newline toks <|> first.map (·.1.line) <|> (toks.find? fun t => match t.tok with | .ident x => isMlirName x || x == "mlir_value" | _ => false).map (·.line) <|> computedDefaultLine prog ds <|>
    openVectorLine toks <|> computedIndexLine [] toks <|> openTypeLine prog [] toks <|> appliedArgumentLine (prog.generics.map (·.1)) toks <|>
    typeSubjectLine prog toks <|> expectedMemberLine prog .newline toks <|> appliedMemberLine toks <|> bracketsLine toks <|> bareBracesLine prog .newline toks <|>
    if Comptime.usesComptime prog || passesOrigins prog toks || writesTypeExpression prog toks ||
        visitsOpenPairs prog toks || prog.imported.contains "reflect_fn" || givesPlaces toks then some 1 else none

end MojoGrimoire.Parse
