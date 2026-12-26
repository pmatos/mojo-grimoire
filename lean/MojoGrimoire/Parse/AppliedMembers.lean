import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Parse.Words

/-!
A member of a generic type of the library whose arguments are written, such as
`List[Int].T` (#1224): a type, a number or a flag, which compile-time code
gives. A call of a method, `List[Int].__init__()`, is no such member.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The generic types of the library whose members may follow their arguments. -/
def memberedGenerics : List Name :=
  ["List", "Array", "Optional", "Dict", "Set", "Deque", "LinkedList", "BinaryHeap", "Variant", "Tuple",
    "Pointer"]

/-- Whether the member `m` is a type by its name, as `T` and `_PointerType`
are: a call of it makes a value. -/
def typeMemberNamed (m : Name) : Bool := ((m.toList.dropWhile (· == '_')).head?).any Char.isUpper

/-- Whether the tokens start with such a type, in brackets its arguments, and
a member of it that is a type or is not called. A member that is a type may
follow the name alone, which has no value for the parameters. -/
def startsMember : List Token → Bool
  | ⟨.ident x, _⟩ :: ⟨.sym ".", _⟩ :: ⟨.ident m, _⟩ :: _ => memberedGenerics.contains x && typeMemberNamed m
  | ⟨.ident x, _⟩ :: ts => memberedGenerics.contains x && ts.head?.any (·.tok == .sym "[") &&
    (closedBrackets 0 ts).any fun (_, rest) => match rest with
      | ⟨.sym ".", _⟩ :: ⟨.ident m, _⟩ :: after => typeMemberNamed m || !after.head?.any fun t => t.tok == .sym "(" || t.tok == .sym "["
      | _ => false
  | _ => false

/-- Whether the tokens start with a type with its arguments that is compared with
another one, or with a comparison before such a type: `Optional[Int] == T`. -/
def comparesType : List Token → Bool
  | ⟨.ident x, _⟩ :: ts => generic x && (closedAfter ts).any fun t => t == .sym "==" || t == .sym "!="
  | ⟨.sym s, _⟩ :: ⟨.ident x, _⟩ :: ts =>
    (s == "==" || s == "!=") && generic x && (closedAfter ts).any fun t => t != .sym "(" && t != .sym "."
  | _ => false
where
  generic (x : Name) : Bool := memberedGenerics.contains x || ["SIMD", "Scalar"].contains x
  /-- The token after the brackets that the tokens start with. -/
  closedAfter (ts : List Token) : Option Tok := do
    guard (ts.head?.any (·.tok == .sym "["))
    pure (← (← closedBrackets 0 ts).2.head?).tok

/-- Whether the tokens start with a call of the type that a library type names as its member,
which may follow a value: `.T(4)`, as in `xs.T(4)`. -/
def callsMember : List Token → Bool
  | ⟨.sym ".", _⟩ :: ⟨.ident m, _⟩ :: ⟨.sym "(", _⟩ :: _ => ["T", "_PointerType"].contains m
  | _ => false

/-- The line of the first such member, comparison or call among the tokens. -/
def appliedMemberLine : List Token → Option Nat
  | [] => none
  | t :: ts => if startsMember (t :: ts) || comparesType (t :: ts) || callsMember (t :: ts) then some t.line else appliedMemberLine ts

/-- Whether such a member is next, of a type that no variable hides. -/
def atAppliedMember : P Bool := do
  let st ← get
  pure (startsMember st.toks && !st.toks.head?.any fun t => match t.tok with
    | .ident x => st.locals.contains x
    | _ => true)

/-- Whether such a member is next and is a type by its name. Any other member where a type
stands is an error of its own (`memberOfApplied`). -/
def atAppliedType : P Bool := do
  if !(← atAppliedMember) then return false
  let ts := (← get).toks.drop 1
  let after := if ts.head?.any (·.tok == .sym "[") then ((closedBrackets 0 ts).map (·.2)).getD [] else ts
  pure (match after with
    | _ :: ⟨.ident m, _⟩ :: _ => typeMemberNamed m
    | _ => false)

/-- Reads the name of such a type with its arguments, whose brackets `value` and
`type` read, and gives its text. -/
def memberedName (value : P Expr) (type : P Ty) (fuel : Nat) : P String := do
  let x ← ownName (← name)
  if ← atSym "[" then return x ++ (← bracketText value type fuel)
  pure x

/-- Reads `type_of(e)`, or such a type with its arguments before a member, if one is
next, and gives its text. -/
def computedName? (value : P Expr) (type : P Ty) (fuel : Nat) : P (Option String) := do
  if ← atTypeOf then some <$> typeOfText value type fuel
  else if ← atAppliedMember then some <$> memberedName value type fuel
  else pure none

/-- Whether an applied type that was just read in an expression ends there: it is
an argument, or compared with another type. -/
def endsType : P Bool := do
  pure ((← peek).any [.sym ",", .sym ")", .sym "]", .sym ":", .sym "==", .sym "!="].contains)

end MojoGrimoire.Parse
