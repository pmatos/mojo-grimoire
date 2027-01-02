import MojoGrimoire.Check.Env
import MojoGrimoire.Parse.Term
import MojoGrimoire.Core.AtomicRules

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
it takes, if `t` is one. The scope of an `Atomic` is no type. -/
def typeCounts? (x : Name) (t : Ty) : Option (Nat × Nat) := do
  let .fn ps r _ := t | none
  let _ ← appliedGeneric? r
  pure ((ps.types.filter (!isAtomicScope ·)).length, if x == "Array" then 2 else (libraryArity x).getD 1)

/-- Reads what follows the application `t` of the generic type `x` (`appliedTerm`). A call that an initializer of an
extension may take keeps its arguments as they are written too (`extendedMake`). -/
def extendedTerm (x : Name) (t : Ty) (values args : P (List Expr)) (value : P Expr) : P Term := do
  if !((← get).extended.contains (x, true) && (← atSym "(")) then return ← appliedTerm x t values args value
  let st ← get
  let _ ← next
  let es ← args
  set st
  let e := (← appliedTerm x t values args value).toExpr
  return .expr (.call extendedMake (e :: typeValue t :: es))

/-- Reads what follows the application `t` of the generic type `x` (`extendedTerm`). A call of
one that has fewer types than it takes fits no initializer, but for an empty tuple, and one
that has more is an error before the arguments of the call are looked at. -/
def countedTerm (x : Name) (t : Ty) (values args : P (List Expr)) (value : P Expr) : P Term := do
  if let some (given, taken) := typeCounts? x t then
    let short := given < taken && (x != "Tuple" || (← peek2) != some (.sym ")"))
    if short || given > taken && !["Tuple", "Variant"].contains x && !libraryTakes x given then
      if ← acceptSym "(" then
        let es ← args
        return .expr (if short then misfitCall x (es.map (splitKeyword · |>.2)) else .list t [])
  extendedTerm x t values args value

/-- Reads an application of `Array` that has not two arguments, and what follows, if one is
next; `applied` reads the type. -/
def countedArray? (applied : P Ty) (values args : P (List Expr)) (value : P Expr) : P (Option Term) := do
  let st ← get
  if let .ok (t@(.fn _ r _), after) := applied.run st then
    if appliedGeneric? r == some "Array" then
      set after
      return some (← countedTerm "Array" t values args value)
  return none

/-- Reads an expression that starts with the name `List`, no variable: `List[T]()`,
`List[T](e₁, …, eₙ)`, the type alone, or the name `List` alone.
`type` and `types` read one type and the rest of several, `values`, `args` and `value` as for
`appliedTerm`. -/
def listTerm (type : P Ty) (types : P (List Ty)) (values args : P (List Expr))
    (value : P Expr) : P Term := do
  let _ ← next
  unless ← acceptSym "[" do
    return .place (.var "List")
  if ← acceptSym "]" then return ← countedTerm "List" (appliedTy "List" []) values args value
  let t := typeArgument (← heldType (asArgument true type))
  if ← acceptSym "," then
    let ts ← types
    unless ts.isEmpty do return ← countedTerm "List" (appliedTy "List" (t :: ts)) values args value
  else expectSym "]"
  if ← atSym "." then return .place (.var (Print.tyText (.list t)))
  unless ← acceptSym "(" do return .expr (typeValue (.list t))
  match ← args with
  | [] => return .expr (.list (.list t) [])
  | es => return .expr (.listInit t es)

/-- The callee of a call of `f` that nothing else in inference takes, in the program `prog`: a
generic type of the library that the file knows and whose arguments do not give its parameters fits no initializer. -/
def unboundCallee (prog : Program) (f : Name) : Name :=
  if (["Optional", "Dict", "Array", "Span"].contains f || ["Set", "Counter"].contains f && prog.imported.contains f) &&
      (Check.findStruct prog f).isNone && (Check.findFun prog f).isNone then noMatchName f else f

/-- The call `f(args)` of a name of the library or of a struct with empty brackets, `g[]`:
they give a function nothing, and are an error of a type without parameters, as any
argument there is. A type of the library under a name of its own, `Path[]`, has none,
and one that only the library's functions name keeps its hidden name (`hasherName`). -/
def emptyBracketsCall (prog : Program) (f g : Name) (args : List Expr) : Expr :=
  if (Check.findStruct prog f).isSome || [hasherName, writerName, neverName, noneTypeName].contains f then .call f args
  else if (Check.preludeFunctions ++ Check.preludeOverloaded).contains g then .call g args
  else if (Check.findStruct prog g).isSome || Check.preludeTypes.contains g then
    .callValue .unknown (.place (.index (.var g) (.int 0))) args
  else .call f args

end MojoGrimoire.Parse
