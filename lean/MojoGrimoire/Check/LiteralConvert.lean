import MojoGrimoire.Check.Expr

/-!
The elements of a literal that initializes a value of a type expected
where it stands, in a declaration, an assignment or a `return` (#1397).
The compiler types each element and converts it to the element type
before it types the next one, so an element that does not convert comes
before the errors of any later element. A literal passed to a function, a
method or an initializer is typed whole first, and is checked as
`MojoGrimoire.Check.Expr` says. An array literal inside of the wrong
length fits no initializer once its own elements are typed, before the
next element is. Once every element converts, the literal is checked as
before: the literal itself, when it is an array of the wrong length or
an `Int` of any length but 1, fails later.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The type that the elements of a literal initializing a value of the
type `t` convert to: the elements of a list or an array, and an `Int`,
which a literal of one `Int` initializes. -/
def literalElemTarget : Ty → Option Ty
  | .list u | .array u _ => some u
  | .int => some .int
  | _ => none

/-- Copies the elements `es` of a literal, once they convert, as building it
does. A literal inside is built before the next element is typed
(`convertElems`). -/
def copyElems (prog : Program) : List Expr → CheckM Unit
  | [] => pure ()
  | e@(.place _) :: es | e@(.call ..) :: es | e@(.method ..) :: es => do
    discard (checkExprAs prog false e)
    copyElems prog es
  | _ :: es => copyElems prog es

/-- Types the element `e` of a literal, where a subscript read late is read
at once (#1398). The index of such a subscript converts before it is
copied. -/
def typeElem (prog : Program) (e : Expr) : CheckM Ty :=
  let typed := typeArg prog e true
  match e with
  | .call f _ | .withDrops (.call f _) .. => if lateGetter prog f then tierLast typed else typed
  | _ => typed

/-- Types and converts the elements `es` of a literal whose elements have
the type `u`, one at a time and in order, the next typed only once the one
before converts (#1397), a function of the program named as a value as
`valueAt` says. An element that does not convert is a type mismatch. A
literal inside converts its own elements the same way, and is then built
(`copyElems`); a pointer or a view made with its type, `Pointer[T, o](to=x)`, is no literal. Where `u` takes
no literal, or is an array of another length, it fits no initializer of
`u` once its own elements are typed. A type written before what a value of it is made of, a pointer or a
struct that holds one, is no literal. -/
def convertElems (prog : Program) (u : Ty) : List Expr → CheckM Unit
  | [] => pure ()
  | e@(.list (.struct _) _) :: es | e@(.list (.listIter ..) _) :: es
  | e@(.withDrops (.list (.struct _) _) ..) :: es | e@(.withDrops (.list (.listIter ..) _) ..) :: es => do
    expectArg .call u (← valueAt prog u e (typeElem prog e))
    convertElems prog u es
  | .list _ inner :: es | .withDrops (.list _ inner) .. :: es => do
    match literalElemTarget u with
    | some v =>
      convertElems prog v inner
      if let .array _ n := u then
        unless inner.length == n do throw (CheckError.noMatchingInit u)
      copyElems prog inner
    | none => rejectAfter (ownArgs prog inner) (CheckError.noMatchingInit u)
    convertElems prog u es
  | e :: es => do
    expectArg .call u (← valueAt prog u e (typeElem prog e))
    convertElems prog u es
  termination_by es => sizeOf es

/-- Types and converts the elements of the literal `e` that initializes a
value of the type `t` (`convertElems`), where a type is expected: the
literal has one, or an `Int` is expected. The state is left as it was. -/
def convertLiteral (prog : Program) (t : Ty) (e : Expr) : CheckM Unit := do
  if let (.list lt es, some u) := (e, literalElemTarget t) then
    unless lt == .unknown && t != .int do
      let s ← get
      inTypePhase (convertElems prog u es)
      set s

end MojoGrimoire.Check
