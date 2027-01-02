import MojoGrimoire.Comptime.FunctionTraits
import MojoGrimoire.Comptime.Match
import MojoGrimoire.Parse.FunctionConversions

/-!
What a function type that bounds a type parameter takes beyond the types of the calls (#1917).

`def(Int) -> Int` takes a function by its name, a closure, a constant and a value whose own type is
such a parameter. It takes no value of the type `def(Int) thin -> Int` whose function is not known: a
variable, a parameter, one in brackets too, a field or a conditional expression of that type. And
the function given may be one that converts to the function type only in a way that fails (`MojoGrimoire.Parse.conversion?`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

mutual
/-- The variables that the statement `s` declares, each with the type that it writes and its first value. -/
def Stmt.declared : Stmt → List (Name × Ty × Option Expr)
  | .decl x t e => [(x, t, e)]
  | .ifElse _ a b => Stmt.blockDeclared a ++ Stmt.blockDeclared b
  | .whileLoop _ body => Stmt.blockDeclared body
  | _ => []

/-- Those that the statements `ss` declare (`Stmt.declared`). -/
def Stmt.blockDeclared : List Stmt → List (Name × Ty × Option Expr)
  | [] => []
  | s :: ss => Stmt.declared s ++ Stmt.blockDeclared ss
end

/-- The place that the argument `e` names. -/
def argumentPlace? : Expr → Option Place
  | .place q | .transfer q | .copy q => some q
  | _ => none

/-- Whether the variable `x` was given a function of the type `def(…) thin`, by the declarations `ds` of
a body, the last one first, and the parameters `ps` of its function: `named` says which names are functions of the
program. A variable without a written type holds what its first value is. -/
def holdsThin (named : Name → Bool) (ps : List Param) (ds : List (Name × Ty × Option Expr)) (x : Name) : Bool :=
  match ds with
  | [] => ps.any fun p => p.name == x && (p.ty matches .fn ..)
  | (y, t, e) :: ds =>
    if x != y then holdsThin named ps ds x else
    match t, e.bind argumentPlace? with
    | .fn .., _ => true
    | .unknown, some (.var z) => holdsThin named ps ds z || named z && !ds.any (·.1 == z) && !ps.any (·.name == z)
    | _, _ => false

/-- Whether the argument `e` is a place that holds a function of the type `def(…) thin` in the running program,
not one whose own type is a type parameter, a parameter in brackets of such a type, or a conditional expression. -/
def holdsThinFunction (sc : Scope) (e : Expr) : M Bool := do
  let given := sc.names.filterMap fun (_, m) => if let .type t := m then some t else none
  let params := sc.within.params.filter fun p => !given.contains p.ty
  match argumentPlace? e with
  | some (.var x) =>
    let source := (← get).source
    pure (holdsThin (fun f => source.funs.any (·.name == f)) params (Stmt.blockDeclared (sc.wrap [])).reverse x)
  | some (.field q a) =>
    let some (.struct s) ← typeOf sc (.place q) | return false
    pure (((← sourceStruct? (familyOf s)).bind (·.fields.lookup a)).any (· matches .fn ..))
  | _ =>
    -- The value of a parameter in brackets is not known where its function is checked.
    let st ← get
    pure (match e with | .call f _ => f == condCall || (st.norms.lookup f).isSome | _ => false)

/-- Whether a function of the type `t` is declared `raises`, whatever it raises, and returns a reference. The call that
a function type as a trait asks for gives a value then, so no such trait takes it (#1918). -/
def raisesWithReference (t : Ty) : Bool :=
  match t with
  | .fn _ r _ => (Raising.ofFnTy t).written && (referenceResult? r).isSome
  | _ => false

/-- The error of a function of the type `t` given for the type parameter `p`, which a function type bounds,
where the conversion to it fails (`MojoGrimoire.Parse.conversion?`), or a place holds the function (`held`). -/
def boundConversionError? (p : CtParam) (t : Ty) (held : Bool) : Option CheckError := do
  let want ← calledAs? p
  if held || raisesWithReference t then some (.typeMismatch want t) else
  match conversion? t want with
  | some (.broken changes) => some (Misbinding.broken changes).error
  | _ => none

end MojoGrimoire.Comptime
