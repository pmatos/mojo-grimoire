import MojoGrimoire.Parse.ListCalls
import MojoGrimoire.Parse.PointerInfer
import MojoGrimoire.Parse.Range

/-!
The stored parts of a view (#1822).

A `Span` holds a pointer to its first element, `_data`, and its number of elements, `_len`. A read of one is the call of
`unsafe_ptr` or `__len__`. `s.as_ref()` is the pointer to the first element, with the origin of the elements.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether `t` is a view of elements, and not one of a text. -/
def elementsView (t : Option Ty) : Bool :=
  match t with
  | some (.listIter (.struct "$text") _) => false
  | some (.listIter _ (.view _)) => true
  | _ => false

/-- The value of the stored part `f` of the view `p` of type `t`, as a place that is only read. -/
def TyEnv.viewPart? (prog : Program) (env : TyEnv) (p : Place) (t : Option Ty) (f : Name) : Option InferredPlace := do
  guard (elementsView t)
  match f with
  | "_len" => return ⟨.deref "$refItem" (.method p "__len__" []), some .int, false⟩
  | "_data" =>
    let e : Expr := .method p "unsafe_ptr" []
    return ⟨.deref "$refItem" e, exprTyAt prog env.located e, false⟩
  | _ => none

/-- The call `p.as_ref()` of a view of type `t`: the pointer to its first element. A call of a stored part is one of its
value. -/
def TyEnv.viewReference? (prog : Program) (env : TyEnv) (p : Place) (t : Option Ty) (m : Name) (typed : Thunk (List TypedArg)) :
    Option (Expr × Option Ty) := do
  guard (["as_ref", "_len", "_data"].contains m && elementsView t)
  if let some part := env.viewPart? prog p t m then
    return (.callValue (part.ty.getD .unknown) (.place part.place) (typed.get.map (·.1)), none)
  guard typed.get.isEmpty
  let first : Expr := .method (.deref "$refPointer" (.method p "unsafe_ptr" [])) "__getitem__" []
  let e : Expr := .method (.deref "$refItem" first) pointerMaker []
  return (e, exprTyAt prog env.located e)

/-- The assignment of `e` to the stored part `p.f` of a view, which `place` and `infer` read: another view of the same place takes its
stead. -/
def viewPartChange? (place : Place → InferredPlace) (infer : Ty → Expr → Expr × Option Ty) (p : Place) (e : Expr) : Option Stmt := do
  let .field q f := p | none
  guard (["_len", "_data"].contains f)
  let v := place q
  guard (elementsView v.ty)
  let (first, length) : Expr × Expr :=
    if f == "_len" then (.method v.place "unsafe_ptr" [], (infer .int e).1)
    else ((infer .unknown e).1, .method v.place "__len__" [])
  let start : Place := match first with
    | .place r => r
    | r => .deref "$refPointer" r
  return .assign v.place (.method start spanMethod [length])

end MojoGrimoire.Parse
