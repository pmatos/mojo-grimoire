import MojoGrimoire.Comptime.Opened

/-!
The types of a file that only compile-time code gives a meaning, found in its
tokens: a vector type that computes its number of lanes (#1813), and a type that
leaves parameters open (#2052).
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

/-- The line of the first vector type among the tokens whose parameters are not
written out (`simdArguments`), or of the first array whose length is computed. -/
def openVectorLine : List Token → Option Nat
  | [] => none
  | t :: ts =>
    let written (x : Name) : Bool := (simdArguments x).run { toks := ts, lines := [], bodies := [] } matches .ok _
    match t.tok with
    | .ident x => if x == "Array" && ts.head?.any (·.tok == .sym "[") && (bracketsCall ts || computesLength ts) then some t.line else
        if isSimdName x && ts.head?.any (·.tok == .sym "[") && (closedBrackets 0 ts).isSome && !written x then
        some t.line else openVectorLine ts
    | _ => openVectorLine ts

/-- Whether the parameter whose type starts with `Tuple`, before the tokens, takes
tuples of any types: `x: Tuple` and `x: Tuple[...]`. -/
def anyTuple : List Token → Bool
  | ⟨.sym "[", _⟩ :: ⟨.sym "...", _⟩ :: ⟨.sym "]", _⟩ :: t :: _ | t :: _ => t.tok == .sym "," || t.tok == .sym ")"
  | [] => false

/-- The line of the first type in the tokens that leaves parameters open
(#2052): one of the library or of the program `prog` with `_` in its brackets,
or one of the library with none after `:` or in brackets. So is a type that is a
parameter of the type of another value, `x.T`. `heads` are the names
before the brackets around. -/
def openTypeLine (prog : Program) (heads : List Name) : List Token → Option Nat
  | ⟨.ident x, _⟩ :: ⟨.sym "[", l⟩ :: ts =>
    if spelledGenerics.contains x && spelledOut 1 ts then some l else openTypeLine prog (x :: heads) (⟨.sym ",", l⟩ :: ts)
  | ⟨.sym ":", _⟩ :: ⟨.ident "Tuple", l⟩ :: ts => if anyTuple ts then some l else openTypeLine prog heads (⟨.ident "Tuple", l⟩ :: ts)
  | ⟨.sym a, l⟩ :: ⟨.ident x, l'⟩ :: ⟨.sym ".", _⟩ :: ⟨.ident k, l''⟩ :: ts =>
    if (a == ":" || a == "->") && Comptime.openLibrary.any (·.2.any (·.1 == k)) then some l
    else openTypeLine prog heads (⟨.ident x, l'⟩ :: ⟨.ident k, l''⟩ :: ts)
  | ⟨.sym a, l⟩ :: ⟨.ident x, l'⟩ :: t :: ts =>
    let library := (Comptime.openLibrary.lookup x).isSome
    let around := heads.head?.any fun h => (Comptime.openLibrary.lookup h).isSome || (Check.findStruct prog h).isSome
    let ends := [.sym ",", .sym "]"].contains t.tok
    if (a == "," && ends && (around && (x == "_" || library) || heads.head? == some "Tuple" && x == "_")) || (a == ":" && library && (ends || t.tok == .sym ")" || t.tok == .sym "=")) then
      some l
    else openTypeLine prog heads (⟨.ident x, l'⟩ :: t :: ts)
  | ⟨.sym "[", _⟩ :: ts => openTypeLine prog ("" :: heads) ts
  | ⟨.sym "]", _⟩ :: ts => openTypeLine prog (heads.drop 1) ts
  | _ :: ts => openTypeLine prog heads ts
  | [] => none
termination_by ts => 2 * ts.length

end MojoGrimoire.Parse
