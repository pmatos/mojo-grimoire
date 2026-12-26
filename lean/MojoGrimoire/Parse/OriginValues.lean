import MojoGrimoire.Core.WrittenValue
import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Parse.EllipsisValues
import MojoGrimoire.Parse.PointerSyntax
import MojoGrimoire.Parse.Words

/-!
The places of the origin of a reference, `ref [a, b.x]`, where any of them may
be written as an expression (#1596): `(a)` is the place `a`, `a[i]` is an
element of it whatever the index, and an expression that is no place is a
value, which has no place in memory (`MojoGrimoire.Core.spelledName`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The part of an origin that the expression `e` names, if it is a place that
starts from a variable. -/
def placePart? : Expr → Option OriginPart
  | .place p => steps p []
  | _ => none
where
  /-- The part that the place `p` names, before the steps `ss`. A type with its
  arguments, `Array[Int, 2]`, is no variable. An index that is neither a number
  nor a name stands for any. -/
  steps : Place → List OriginStep → Option OriginPart
    | .var x, ss => if x == "None" || x.contains '[' then none else some ⟨x, ss⟩
    | .field p f, ss => steps p (.field f :: ss)
    | .index p i, ss =>
      let index : IndexExpr := match i with
        | .int n => .number (toString n)
        | .place (.var x) => .var x
        | _ => .number "0"
      steps p (.indexBy index :: ss)
    | _, _ => none

/-- The names in the text `ts` of a value or a type, but those of members, after a
`.`, and of parameters, before a `=`. -/
def writtenWords (ts : List Tok) : List Name :=
  (ts.zip ((.newline :: ts).zip (ts.drop 1 ++ [.newline]))).filterMap fun
    | (.ident x, before, after) =>
      if before == .sym "." || after == .sym "=" || ("None" :: expressionKeywords ++ keywords).contains x then none else some x
    | _ => none

/-- The text of the tokens `ts` of a value or a type, with `...` for the call that
stands for it (`withEllipsisValues`). -/
def writtenText (ts : List Tok) : String :=
  (spell none ts).replace (ellipsisType ++ "()") "..."

/-- Reads the expressions among the places of an origin, each with `value`, up
to the bracket `closing` and past it. -/
def valueParts (value : P Expr) (closing : String) : Nat → P (List OriginPart)
  | 0 => fail "an origin too long"
  | fuel + 1 => do
    let parts ← if (← atKw "origin_of") && (← peek2) == some (.sym "(") then do
        let _ ← next
        let _ ← next
        valueParts value ")" fuel
      else do
        let toks := (← get).toks
        let e ← value
        let read := (toks.take (toks.length - (← get).toks.length)).map (·.tok)
        pure [(placePart? e).getD ⟨spelledName valueMark (writtenWords read) (writtenText read), []⟩]
    if ← acceptSym "," then return parts ++ (← valueParts value closing fuel)
    expectSym closing
    return parts

/-- Whether the part `p` of an origin, as `refPlaces` reads it, is no place but a
value or a type that is written out: a literal, or `List[T]`. -/
def writtenOut (p : OriginPart) : Bool :=
  p.root.toList.head?.any (fun c => c.isDigit || c == '"') || p.root == "List" && !p.steps.isEmpty

/-- Reads the places of the origin of a reference, after its `[` and up to its
`]`, with `value` as the reader of an expression: names and their parts (`refPlaces`), or else expressions (`valueParts`),
also where a part is a value or a type (`writtenOut`), whose names count.
What neither reads is the error of the first. -/
def writtenOrigin (value : P Expr) (views : List Name) (fuel : Nat) : P (List OriginPart) := do
  let start ← get
  match (refPlaces views fuel).run start with
  | .ok (parts, st) =>
    if parts.any writtenOut then
      if let .ok (parts, st) := (valueParts value "]" fuel).run start then set st; return parts
    set st; return parts
  | .error err =>
    match (valueParts value "]" fuel).run start with
    | .ok (parts, st) => set st; return parts
    | .error _ => throw err

end MojoGrimoire.Parse
