import MojoGrimoire.Check.BitCopies
import MojoGrimoire.Core.MadeCopies
import MojoGrimoire.Parse.TupleTypes
import MojoGrimoire.Parse.WholeValues

/-!
A value made from another of its type by keyword, `T(copy=x)` and `T(move=x^)`
(#1594, #1740).

Every type of the language that can be copied or moved has these two
constructors, those of the standard library included. `T(copy=x)` copies the
place `x`, unless this is its last use, and `T(move=x)` takes a value, which a
place gives by an implicit copy. Where a program can see that the value moves,
both are calls of a function (`MojoGrimoire.Core.copyMaker`, #1891).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The value `e`, whose type is known where it stands, written out as one of the
type `t` when it is a literal. -/
def literalOf (t : Ty) (e : Expr) : Expr :=
  match t, e with
  | .list _, .list .unknown es | .array .., .list .unknown es => .list t es
  | .int, _ | .bool, _ | .num _, _ | .string, .str _ => .call (Print.tyText t) [e]
  | _, _ => e

/-- Whether a program may see that a value of the type `t` moves: the type is a
struct, a list or an array, and no view of a text. -/
def seenMoving (t : Ty) : Bool := t matches .struct _ | .list _ | .array .. && !isTextSpan t

/-- The value that `T(x=e)` makes, where `x` is `copy` or `move` and `t` is the
type `T`, or none when the call leaves it to `e`. It is none when the type cannot be
copied or `e` is no `T`. -/
def TyEnv.copyOrMove (prog : Program) (env : TyEnv) (t : Option Ty) (x : Name) (e : Expr) : Option Expr := do
  let r := inferExpr prog env (t.getD .unknown) e
  let t ← t <|> materialized r.1 r.2
  let whole (p : Place) := (inferPlace prog env p).ty == some t
  let made (e : Expr) := Expr.call ((if x == "copy" then copyMaker else moveMaker) (Print.tyText t)) [e]
  if x == "copy" && copyingOf prog t == .none then none else
  -- The parameter of `T(copy=x^)` only reads `x`, which `^` then does not end.
  let e : Expr := match x, e with
    | "copy", .transfer p =>
      if p.isPath && !(seenMoving t && trivialType (quietStructs prog.structs) t) then .place p else e
    | _, e => e
  match x, e with
  | _, .transfer p => if whole p then some (if seenMoving t then made e else e) else none
  | "copy", .place p =>
    if whole p then some (if seenMoving t then made e else .copy p) else none
  | "move", .place p => if whole p then some (if seenMoving t then made e else e) else none
  | "copy", _ | "move", _ =>
    let same := materialized r.1 r.2 == some t
    let literal := (untypedList e).isSome || (literalNumber? e).isSome || e matches .str _ | .bool _
    guard (if literal then (argumentFor prog env t r).isSome else same)
    pure (if literal then literalOf t e else if seenMoving t then made e else e)
  | _, _ => none

/-- The names of the types of the library that a call names with no arguments
of its own, though they have some: the value gives them. -/
def ofBareType (f : Name) (t : Ty) : Bool :=
  match f with
  | "List" => (t matches .list _)
  | "Array" => (t matches .array ..)
  | "Optional" => isOptionalTy t
  | "Tuple" => isTupleTy t
  | "Variant" => (typeName t |> isVariantName)
  | "Span" => !(t matches .list _) && isView t
  | "Dict" => isDictTy t
  | _ => false

/-- The call of the type `f` of dictionaries, without its arguments in brackets, on the
`values`, of which none is an initializer: no value gives the types. -/
def bareTable (f : Name) (values : List Expr) : Option Expr :=
  if f == "Dict" then some (.call (noMatchName f) values) else none

/-- The type of the library that `f` names as a callee, with its arguments. -/
def writtenType? (prog : Program) (f : Name) : Option Ty :=
  match namedType f with
  | .struct _ | .noneType => match appliedArguments prog (tupleName [f]) with
    | some [t@(.array ..)] => some t
    | _ => none
  | t => some t

/-- What the call of the library's type `f` on the value `e` alone, given by the
name `x`, makes, when `x` is `copy` or `move`: `Int(copy=n)` or
`Array[Int, 2](copy=a)`. `written` is the type when the callee does not tell it. -/
def TyEnv.libraryCopy (prog : Program) (env : TyEnv) (written : Option Ty) (f x : Name) (e : Expr) : Option Expr := do
  guard ((x == "copy" || x == "move") && (env.lookup f).isNone && (findStruct prog f).isNone && (findFun prog f).isNone)
  let r := inferExpr prog env .unknown e
  let written := written <|> writtenType? prog f
  let bare := (materialized r.1 r.2).any (ofBareType f)
  guard (written.isSome || ["List", "Array", "Optional", "Tuple", "Span", "Dict", "Variant"].contains f)
  let made := if written.isNone && !bare then none else env.copyOrMove prog written x e
  pure (made.getD (.call (noMatchName f) [borrowedTransfer e]))

end MojoGrimoire.Parse
