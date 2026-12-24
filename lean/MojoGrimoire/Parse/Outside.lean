import MojoGrimoire.Parse.Monad
import MojoGrimoire.Check.Errors

/-!
An excluded construct, and why a text is no program of the subset: a
syntax error, or a construct outside the subset (#180). The walks that find
them are the subset's own (`MojoGrimoire.Parse.Subset`); this module holds
what one is, the messages that name them, and the check of a type argument
applied to a struct of the program, which needs only the tokens and the
program's struct names.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- A construct outside the subset: the line where the statement that
holds it starts, and what the construct is. -/
structure Outside where
  line : Nat
  message : String
  deriving DecidableEq, Repr

/-- Why the text of a `.mojo` file is no program of the subset: a syntax
error, or a construct outside the subset; or an error of its compile-time
code, which is found while the program without it is made (#1814). -/
inductive ReadError where
  | syntax (e : SyntaxError)
  | outside (o : Outside)
  | rejected (r : Check.Rejection)
  deriving BEq

/-- What a function inside a function, a `lambda` or their trait is (#937). -/
def outsideNested : String := "a function inside a function, a `lambda` or a function type that is not `thin`"

/-- Whether `thin` is among the effects of a function type that the tokens
start with: `raises`, `thin` and `abi("…")`, in any order. -/
def thinFollows : List Token → Bool
  | [] => false
  | t :: ts =>
    if t.tok == .ident "abi" then match ts with
      | _ :: _ :: _ :: ts => thinFollows ts
      | _ => false
    else t.tok == .ident "thin" || (t.tok == .ident "raises" && thinFollows ts)

/-- Whether the function type is `thin` whose tokens after its `def` are the
ones given, with `d` parentheses open. -/
def isThin : Nat → List Token → Bool
  | _, [] => false
  | d, t :: ts =>
    if t.tok == .sym "(" then isThin (d + 1) ts
    else if t.tok != .sym ")" then isThin d ts
    else if d > 1 then isThin (d - 1) ts
    else thinFollows ts

/-- The line of the first function inside a function, `lambda`, or function
type that is not `thin`, among the tokens after `before` at the depth `d` of
blocks, where `members` says that the block of the file they stand in is a
struct's, a type with cases' or a trait's. A word after `.` or `def` is a name. -/
def nestedLine (d : Nat) (members : Bool) (before : Tok) : List Token → Option Nat
  | [] => none
  | t :: ts =>
    if before == .sym "." || before == .ident "def" && t.tok != .sym "(" then nestedLine d members .newline ts
    else match t.tok with
    | .indent _ => nestedLine (d + 1) members t.tok ts
    | .dedent => nestedLine (d - 1) members t.tok ts
    | .ident "lambda" => some t.line
    | .ident "struct" | .ident "enum" | .ident "union" | .ident "trait" => nestedLine d (d == 0 || members) t.tok ts
    | .ident "def" =>
      if (ts.head?.map (·.tok)) == some (.sym "(") then
        if isThin 0 ts then nestedLine d members t.tok ts else some t.line
      else if d ≥ 2 || (d == 1 && !members) then some t.line
      else nestedLine d (members && d != 0) t.tok ts
    | _ => nestedLine d members t.tok ts

/-- What a free function with an `out` parameter named `self` is. -/
def outsideOutSelf : String := "a free function with an `out` parameter named `self`"

/-- Range operations not yet covered (#239, #1387). -/
def outsideRange : String := "a range length, reversal or overloaded type name"

/-- A loop whose iterable has no supported traversal. -/
def outsideFor : String := "a `for` loop over an iterable other than `range`, a list, an array or a list iterator"

/-- A `for var` or `for ref` loop the model does not cover (#1594). -/
def outsideBinding : String :=
  "a `for var` or `for ref` loop over an iterable other than a list it may borrow"

/-- What a type argument applied to the struct `n` of the program is, as in
`List[…]` or `Array[…]` where the program declares that struct: the struct
takes no type arguments, and the compiler rejects the application. -/
def outsideShadow (n : Name) : String := s!"a type argument applied to the struct `{n}`"

/-- What the function `f` of the program used as a value is. -/
def outsideFunValue (f : Name) : String := s!"the function `{f}` used as a value"

/-- What a place in the result of a call of a value, `fs[0](x).y`, is. -/
def outsideValueCall : String := "a field or method of the result of a call of a value"

/-- What a pattern for the rest of a list that is no name, `[a, *[b, c]]`,
is (#1810). -/
def outsideRest : String := "a pattern after `*` that is no name"

/-- The first `comptime match`, or `enum` or `union` with parameters, among the
tokens of a program (#1810). -/
def outsideCases : List Token → Option Outside
  | a :: b :: c :: rest =>
    if a.tok == .ident "comptime" && b.tok == .ident "match" then some ⟨a.line, "a `comptime match`"⟩
    else if (a.tok == .ident "enum" || a.tok == .ident "union") && c.tok == .sym "[" then
      some ⟨a.line, "an `enum` or a `union` with parameters"⟩
    else outsideCases (b :: c :: rest)
  | _ => none

/-- What `List[T](…)` with arguments is when `T` is a function type: Mojo
gives its elements another type, which the subset does not have. -/
def outsideFnListInit : String := "`List[T](…)` of a function type `T`, with arguments"

/-- What a second function of the name `f`, or a second method of the
struct `s`, is when the two are overloads. -/
def outsideOverload : Option Name → Name → String
  | none, f => s!"an overloaded function `{f}`"
  | some s, f => s!"an overloaded method `{s}.{f}`"

/-- What a use of the member `m` of a list is, a member of the standard
library's `List` whose types the model does not have yet (#911). -/
def outsideListMember (m : Name) : String := s!"the member `{m}` of a list"

/-- What a use of the member `m` of a String is, a member that the model
has no operation for yet (#243, `MojoGrimoire.Check.unmodelledStringMembers`). -/
def outsideStringMember (m : Name) : String := s!"the member `{m}` of a String"

/-- What a use of the member `m` of a literal is, a member that the
model has no operation for yet (#238). -/
def outsideLiteralMember (m : Name) : String := s!"the member `{m}` of a string literal"

/-- What a use of the member `m` of an array is, a member whose types the
model does not have yet (#912, `MojoGrimoire.Check.arrayOutsideMembers`). -/
def outsideArrayMember (m : Name) : String := s!"the member `{m}` of an array"

/-- The first application of a type argument to a name that the program
declares as a struct, `List[…]` or `Array[…]`, in the tokens `toks`, with
the line of the name: the compiler resolves `List` or `Array` to the struct
of the program, which takes no type arguments, and rejects the application.
The model does not read the application yet, so the program is outside the
subset. -/
def shadowApplication (prog : Program) : List Token → Option (Nat × String)
  | [] => none
  | [_] => none
  | t :: u :: rest =>
    match t.tok, u.tok with
    | .ident n, .sym "[" =>
      if (n == "List" || n == "Array") && prog.structs.any (·.name == n) then
        some (t.line, outsideShadow n)
      else shadowApplication prog (u :: rest)
    | _, _ => shadowApplication prog (u :: rest)

/-- The construct of `a` and `b` that comes first in the file, `a` on the
same line. -/
def Outside.first : Option Outside → Option Outside → Option Outside
  | some a, some b => if b.line < a.line then some b else some a
  | a, b => a <|> b

end MojoGrimoire.Parse
