import MojoGrimoire.Comptime.Expand
import MojoGrimoire.Parse.AppliedMembers
import MojoGrimoire.Parse.OutsidePointers
import MojoGrimoire.Parse.Outside
import MojoGrimoire.Parse.DefaultValues
import MojoGrimoire.Parse.PatternLines
import MojoGrimoire.Comptime.Opened
import MojoGrimoire.Parse.VariadicValues

/-!
The types of a file that only compile-time code gives a meaning, found in its
tokens: a vector type that computes its number of lanes (#1813), and a type that
leaves parameters open (#2052). An expression in the place of a type is found in the
program (#1596). The first of these, or of any other code of compile time, is the
line at which a construct outside the subset is reported there.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether the tokens start with brackets that hold a call: `[Int, f(1)]`. -/
def bracketsCall (ts : List Token) : Bool :=
  (closedBrackets 0 ts).any fun (inner, _) => (inner.zip (inner.drop 1)).any fun
    | (.ident f, .sym "(") => f != "def"
    | _ => false

/-- The line of the first vector type among the tokens whose parameters are not
written out (`simdArguments`), or of the first array whose length a call gives. -/
def openVectorLine : List Token → Option Nat
  | [] => none
  | t :: ts =>
    let written (x : Name) : Bool := (simdArguments x).run { toks := ts, lines := [], bodies := [] } matches .ok _
    match t.tok with
    | .ident x => if x == "Array" && ts.head?.any (·.tok == .sym "[") && bracketsCall ts then some t.line else
        if isSimdName x && ts.head?.any (·.tok == .sym "[") && (closedBrackets 0 ts).isSome && !written x then
        some t.line else openVectorLine ts
    | _ => openVectorLine ts

/-- The line of the first type in the tokens that leaves parameters open
(#2052): one of the library or of the program `prog` with `_` in its brackets,
or one of the library with none after `:` or in brackets. So is a type that is a
parameter of the type of another value, `x.T`. `heads` are the names
before the brackets around. -/
def openTypeLine (prog : Program) (heads : List Name) : List Token → Option Nat
  | ⟨.ident x, _⟩ :: ⟨.sym "[", l⟩ :: ts =>
    if spelledGenerics.contains x && spelledOut 1 ts then some l else openTypeLine prog (x :: heads) (⟨.sym ",", l⟩ :: ts)
  | ⟨.sym a, l⟩ :: ⟨.ident x, l'⟩ :: ⟨.sym ".", _⟩ :: ⟨.ident k, l''⟩ :: ts =>
    if (a == ":" || a == "->") && Comptime.openLibrary.any (·.2.any (·.1 == k)) then some l
    else openTypeLine prog heads (⟨.ident x, l'⟩ :: ⟨.ident k, l''⟩ :: ts)
  | ⟨.sym a, l⟩ :: ⟨.ident x, l'⟩ :: t :: ts =>
    let library := (Comptime.openLibrary.lookup x).isSome
    let around := heads.head?.any fun h => (Comptime.openLibrary.lookup h).isSome || (Check.findStruct prog h).isSome
    let ends := [.sym ",", .sym "]"].contains t.tok
    if (a == "," && around && ends && (x == "_" || library)) || (a == ":" && library && (ends || t.tok == .sym ")" || t.tok == .sym "=")) then
      some l
    else openTypeLine prog heads (⟨.ident x, l'⟩ :: t :: ts)
  | ⟨.sym "[", _⟩ :: ts => openTypeLine prog ("" :: heads) ts
  | ⟨.sym "]", _⟩ :: ts => openTypeLine prog (heads.drop 1) ts
  | _ :: ts => openTypeLine prog heads ts
  | [] => none
termination_by ts => 2 * ts.length

/-- Whether the brackets of a generic type of the library among the tokens hold an
expression that is no type in form, as in `List[Int if big else Bool]()`. -/
def appliesToExpression : List Token → Bool
  | [] => false
  | t :: ts =>
    let applied : Bool := match t.tok with
      | .ident x => (["List", "Array"] ++ appliedGenerics).contains x && ts.head?.any (·.tok == .sym "[")
      | _ => false
    let inner := if applied then ((closedBrackets 0 ts).elim [] (·.1)).drop 1 else []
    inner.contains (.ident "if") || inner.head?.any startsNoType || appliesToExpression ts

/-- Whether a type that the program `prog`, of the tokens `toks`, writes is an expression that is no
type in form (`typeOrExpression`), or an array whose length is no number. -/
def writesTypeExpression (prog : Program) (toks : List Token) : Bool :=
  appliesToExpression toks ||
  (programTypes prog).any fun t => (Ty.structNames t).any fun x => isTypeExpression x || x.startsWith "Array["

/-- The line of the first code of compile time, whose tokens are `toks`: a
word `comptime` that names no method, a call of `materialize`, of `conforms_to` or of `rebind`,
a use of `type_of` or of `reflect`, or else the first declaration of `ds` with a default value that
must be computed (#1689), or the first line when only parameters in brackets
are such code (#1814) or the program asks for the name of a function, that of a vector type with such code in its
brackets, that of a type argument that needs it (`appliedArgumentLine`), or that
of a type as a subject, of a member with no type, of one of an applied type or of braces with names (`typeSubjectLine`,
`expectedMemberLine`, `appliedMemberLine`, `namedBracesLine`). -/
def comptimeLine (prog : Program) (ds : List Declared) (toks : List Token) : Option Nat :=
  let names (t : Tok) : Bool := t == .ident "def" || t == .sym "."
  let calls (t : Tok) : Bool := [.sym "(", .sym "[", .sym "."].contains t
  let before := (.newline : Tok) :: toks.map (·.tok)
  let after := (toks.map (·.tok)).drop 1 ++ [.newline]
  let first := (toks.zip (before.zip after)).find? fun (t, b, a) => !names b &&
    (t.tok == .ident "comptime" || (["materialize", "conforms_to", "rebind", typeOfWord, "reflect", "Reflected"].any (t.tok == .ident ·) && calls a))
  nestedLine 0 false .newline toks <|> first.map (·.1.line) <|> computedDefaultLine prog ds <|>
    openVectorLine toks <|> openTypeLine prog [] toks <|> appliedArgumentLine (prog.generics.map (·.1)) toks <|>
    typeSubjectLine prog toks <|> expectedMemberLine prog .newline toks <|> appliedMemberLine toks <|> namedBracesLine [] .newline toks <|>
    if Comptime.usesComptime prog || passesOrigins prog toks || writesTypeExpression prog toks || prog.imported.contains "reflect_fn" then some 1 else none

end MojoGrimoire.Parse
