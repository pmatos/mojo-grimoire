import MojoGrimoire.Parse.Monad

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
error, or a construct outside the subset. -/
inductive ReadError where
  | syntax (e : SyntaxError)
  | outside (o : Outside)
  deriving DecidableEq, Repr

/-- What a free function with an `out` parameter named `self` is. -/
def outsideOutSelf : String := "a free function with an `out` parameter named `self`"

/-- Range operations not yet covered (#239, #1387). -/
def outsideRange : String := "a range length, reversal or overloaded type name"

/-- A loop whose iterable has no supported traversal. -/
def outsideFor : String := "a `for` loop over an iterable other than `range`, a list or a list iterator"

/-- What a type argument applied to the struct `n` of the program is, as in
`List[…]` or `Array[…]` where the program declares that struct: the struct
takes no type arguments, and the compiler rejects the application. -/
def outsideShadow (n : Name) : String := s!"a type argument applied to the struct `{n}`"

/-- What the function `f` of the program used as a value is. -/
def outsideFunValue (f : Name) : String := s!"the function `{f}` used as a value"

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

/-- A write to a field or an element of an operator's result, which the
model has no location for (#238). -/
def outsideOperatorWrite := "a write to a field or element of an operator's result"

/-- Whether the place `p` lies in the result of an operator. -/
def inOperatorResult : Place → Bool
  | .deref _ (.binary ..) | .deref _ (.withDrops (.binary ..) ..) => true
  | .field p _ | .index p _ | .transferred p => inOperatorResult p
  | _ => false

/-- The exclusion of a write to the place `p`, if any (`outsideOperatorWrite`). -/
def writeOutside (p : Place) : Option String :=
  if inOperatorResult p then some outsideOperatorWrite else none

/-- A padding method's fill whose first byte is not ASCII, which pads
with that byte alone, giving text that is not UTF-8 (#238). -/
def outsideFill := "a fill that does not start with an ASCII character"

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
