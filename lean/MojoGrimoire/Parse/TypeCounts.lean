import MojoGrimoire.Check.Env
import MojoGrimoire.Parse.Term

/-!
Types with another number of arguments in brackets than they have parameters (#1600).

`X[](…)` is `X(…)`, whose arguments give the parameters. A call that gives only some of the
parameters fits no initializer, and more arguments than parameters are an error of the type
itself. The rule is in `tests/sweep/type-places/README.md`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Takes the empty brackets away that follow the name `x` of a generic type where the parser
stands and that a call follows. -/
def dropEmptyBrackets (x : Name) : P Unit := do
  let st ← get
  match st.toks with
  | t :: ⟨.sym "[", _⟩ :: ⟨.sym "]", _⟩ :: rest@(⟨.sym "(", _⟩ :: _) =>
    if !st.locals.contains x && (["List", "Array", "SIMD", "Scalar", "Span"].contains x ||
        x != "Tuple" && (← appliesHere x)) then
      -- The call of `Set` alone has a name of its own (`setTypeCall`).
      let t := if x == "Set" then { t with tok := .ident setTypeCall } else t
      set { st with toks := t :: rest }
  | _ => pure ()

/-- How many types the application `t` of the generic type `x` of the library has, and how many
it takes, if `t` is one. -/
def typeCounts? (x : Name) (t : Ty) : Option (Nat × Nat) := do
  let .fn ps r _ := t | none
  let _ ← appliedGeneric? r
  pure (ps.toList.length, if x == "Array" then 2 else (libraryArity x).getD 1)

/-- Reads what follows the application `t` of the generic type `x` (`appliedTerm`). A call of
one that has fewer types than it takes fits no initializer, but for an empty tuple, and one
that has more is an error before the arguments of the call are looked at. -/
def countedTerm (x : Name) (t : Ty) (values args : P (List Expr)) : P Term := do
  if let some (given, taken) := typeCounts? x t then
    let short := given < taken && (x != "Tuple" || (← peek2) != some (.sym ")"))
    if short || given > taken && !["Tuple", "Variant"].contains x then
      if ← acceptSym "(" then
        let es ← args
        return .expr (if short then .call (noMatchName x) (es.map (splitKeyword · |>.2)) else .list t [])
  appliedTerm x t values args

/-- Reads an application of `Array` that has not two arguments, and what follows, if one is
next; `applied` reads the type. -/
def countedArray? (applied : P Ty) (values args : P (List Expr)) : P (Option Term) := do
  let st ← get
  if let .ok (t@(.fn _ r _), after) := applied.run st then
    if appliedGeneric? r == some "Array" then
      set after
      return some (← countedTerm "Array" t values args)
  return none

/-- Reads an expression that starts with the name `List`, no variable: `List[T]()`,
`List[T](e₁, …, eₙ)`, the type alone, or the name before a field (`atListField`) or a call.
`type` and `types` read one type and the rest of several, `values` and `args` as for
`appliedTerm`. -/
def listTerm (type : P Ty) (types : P (List Ty)) (values args : P (List Expr)) : P Term := do
  let _ ← next
  unless ← acceptSym "[" do
    if (← atSym ".") && !(← atListField) then fail "a method of `List` as a value"
    return .place (.var "List")
  if ← acceptSym "]" then return ← countedTerm "List" (appliedTy "List" []) values args
  let t := typeArgument (← heldType type)
  if ← acceptSym "," then
    let ts ← types
    unless ts.isEmpty do return ← countedTerm "List" (appliedTy "List" (t :: ts)) values args
  else expectSym "]"
  unless ← acceptSym "(" do return .expr (typeValue (.list t))
  match ← args with
  | [] => return .expr (.list (.list t) [])
  | es => return .expr (.listInit t es)

/-- The callee of a call of `f` that nothing else in inference takes, in the program `prog`: a
generic type of the library that the file knows and whose arguments do not give its parameters fits no initializer. -/
def unboundCallee (prog : Program) (f : Name) : Name :=
  if (["Optional", "Dict", "Array", "Span"].contains f || ["Set", "Counter"].contains f && prog.imported.contains f) &&
      (Check.findStruct prog f).isNone && (Check.findFun prog f).isNone then noMatchName f else f

end MojoGrimoire.Parse
