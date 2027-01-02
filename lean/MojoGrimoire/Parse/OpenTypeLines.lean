import MojoGrimoire.Comptime.Opened
import MojoGrimoire.Parse.GenericCopies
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

/-- Whether the tokens start with the brackets of an array type whose length is computed,
`[Int, 1 + 2]`: the length is more than one literal or name. -/
def computesLength (ts : List Token) : Bool :=
  (closedBrackets 0 ts).any fun (inner, _) =>
    let length := (inner.reverse.takeWhile (· != .sym ",")).reverse
    let named := (length.drop 1).head? == some (.sym "=")
    length.length > 1 && length.length < inner.length && !named && length.any fun t =>
      ["+", "-", "*", "//", "%", "**", "<<", ">>", "&", "|", "^", "("].any (t == .sym ·) || t == .ident "if"

/-- Whether the tokens start with the brackets of an array type whose length is a name, or of
a set of bits whose size is no whole number: `[Int, n]`, `[2.5]`. -/
def namesLength (g : Name) (ts : List Token) : Bool :=
  (closedBrackets 0 ts).any fun (inner, _) => match g, (inner.dropLast).reverse with
    | "Array", .ident n :: .sym "," :: _ => n != "_"
    | "BitSet", [.float .., .sym "["] => true
    | _, _ => false

/-- The line of the first subscript, among the tokens, of a variable that is bound to a tuple
by an index that is computed, `t[1 + 1]`. `tuples` are the names of such variables so far. -/
def computedIndexLine (tuples : List Name) : List Token → Option Nat
  | ⟨.ident x, l⟩ :: ⟨.sym a, l'⟩ :: ts =>
    let after : List Token := ⟨.sym a, l'⟩ :: ts
    let bound := if a == "=" then ts.head?.any (·.tok == .sym "(") && (closedBrackets 0 ts).any (·.1.contains (.sym ","))
      else a == ":" && ts.head?.any (·.tok == .ident "Tuple")
    if a == "[" && tuples.contains x && (closedBrackets 0 after).any (fun (inner, _) => inner.length > 3 && inner[1]? != some (.sym "-"))
    then some l else computedIndexLine (if bound then x :: tuples else tuples) after
  | _ :: ts => computedIndexLine tuples ts
  | [] => none
termination_by ts => ts.length

/-- The line of the first vector type among the tokens whose parameters are not
written out (`simdArguments`), of the first array whose length is computed, or of the first
length that is no number (`namesLength`). -/
def openVectorLine : List Token → Option Nat
  | [] => none
  | t :: ts =>
    let written (x : Name) : Bool := (simdArguments x).run { toks := ts, lines := [], bodies := [] } matches .ok _
    match t.tok with
    | .ident x => if x == "Array" && ts.head?.any (·.tok == .sym "[") && (bracketsCall ts || computesLength ts) || namesLength x ts then some t.line else
        if isSimdName x && ts.head?.any (·.tok == .sym "[") && (closedBrackets 0 ts).isSome && !written x then
        some t.line else openVectorLine ts
    | _ => openVectorLine ts

/-- Whether the parameter whose type starts with `Tuple` or `Variant`, before the tokens, takes
any types: `x: Tuple` and `x: Tuple[...]`. -/
def anyTuple : List Token → Bool
  | ⟨.sym "[", _⟩ :: ⟨.sym "...", _⟩ :: ⟨.sym "]", _⟩ :: t :: _ | t :: _ => t.tok == .sym "," || t.tok == .sym ")"
  | [] => false

/-- The line of the first type in the tokens that leaves parameters open
(#2052): one of the library or of the program `prog` with `_` in its brackets,
or one of the library with none after `:` or in brackets. So is a type that is a
parameter of the type of another value, `x.T`, and one of the types of literals
(`Comptime.namesLiterals`), with `_` or for a variable that has a value. So is a struct with origin parameters, by its name alone, as the
argument of a generic function, `f[V]()` (#2509). `heads` are the names before the brackets around. -/
def openTypeLine (prog : Program) (heads : List Name) : List Token → Option Nat
  | ⟨.ident x, _⟩ :: ⟨.sym "[", l⟩ :: ts =>
    let leaves := Comptime.namesLiterals prog x && ts.head?.any (·.tok == .ident "_")
    let named := spelledGenerics.contains x || prog.structs.any (·.name == x) || prog.funs.any (·.name == x)
    if named && spelledOut 1 ts || leaves then some l else openTypeLine prog (x :: heads) (⟨.sym ",", l⟩ :: ts)
  | ⟨.sym ":", _⟩ :: ⟨.ident "Tuple", l⟩ :: ts => if anyTuple ts then some l else openTypeLine prog heads (⟨.ident "Tuple", l⟩ :: ts)
  | ⟨.sym ":", _⟩ :: ⟨.ident "Variant", l⟩ :: ts => if anyTuple ts then some l else openTypeLine prog heads (⟨.ident "Variant", l⟩ :: ts)
  | ⟨.sym a, l⟩ :: ⟨.ident x, l'⟩ :: ⟨.sym ".", _⟩ :: ⟨.ident k, l''⟩ :: ts =>
    if (a == ":" || a == "->") && Comptime.openLibrary.any (·.2.any (·.1 == k)) then some l
    else openTypeLine prog heads (⟨.ident x, l'⟩ :: ⟨.ident k, l''⟩ :: ts)
  | ⟨.sym a, l⟩ :: ⟨.ident x, l'⟩ :: t :: ts =>
    let library := (Comptime.openLibrary.lookup x).isSome
    let around := heads.head?.any fun h => (Comptime.openLibrary.lookup h).isSome || (Check.findStruct prog h).isSome
    let ends := [.sym ",", .sym "]"].contains t.tok
    if (a == "," && ends && (around && (x == "_" || library) || heads.head? == some "Tuple" && x == "_")) || (a == ":" && library && (ends || t.tok == .sym ")" || t.tok == .sym "=")) ||
        a == ":" && t.tok == .sym "=" && Comptime.namesLiterals prog x ||
        a == "," && ends && !(Check.refOrigins prog x).isEmpty && heads.head?.any fun h => prog.generics.any (keyCallName ·.1 == h) then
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
type in form (`typeOrExpression`), an array whose length is no number, a function type with parameters in
brackets, or a member or a subscript of a variable or of a type parameter. -/
def writesTypeExpression (prog : Program) (toks : List Token) : Bool :=
  let isVariable (h : Name) : Bool := prog.generics.any (·.2.any (·.1 == h)) || (programBodies prog).any fun fd =>
    fd.params.any (·.name == h) || ((Stmt.blockDeclared fd.body).lookup h).isSome
  let ofVariable (x : Name) : Bool := (Comptime.nameParts x).any fun (h, _) => isVariable h
  appliesToExpression toks || (toks.zip (toks.drop 1)).any (fun (t, u) => t.tok == .ident "def" && u.tok == .sym "[") ||
  (programTypes prog).any fun t => (Ty.structNames t).any fun x => isTypeExpression x || x.startsWith "Array[" || ofVariable x

end MojoGrimoire.Parse
