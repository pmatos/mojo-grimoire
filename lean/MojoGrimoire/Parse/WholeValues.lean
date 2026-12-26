import MojoGrimoire.Parse.InferExpr

/-!
A transfer of a whole value that a call gives, `f()^` (#1594, #1599).

Such a value is in a temporary already, so `f()^` is `f()`. Only where a variable
is given the value does `^` show: `var x = f()` builds the value in `x`, and
`var x = f()^` moves it there from the temporary.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name in a place that stands for a temporary, whose value a variable is
given by a move, and the start of the name of the hidden variable for it. -/
def movedValue : Name := "$moved"

/-- The value that the bound place `p` is, when a call gives it whole, no
reference: a call, no conditional expression and no literal of a dictionary or a
set and no tuple of places (`TyEnv.placeless`), or a subscript of a struct that has a getter and no setter. A transfer `p^` of it is the
value itself (#1594). -/
def TyEnv.wholeValue? (prog : Program) (env : TyEnv) : Place → Option Expr
  | .deref _ e =>
    if e matches .call .. | .method .. && !(e matches .call "$if" _ | .call "$dict" _ | .call "$setOf" _) &&
         !constantOperand e && !env.placeless prog (.deref movedValue e) && !env.refResult prog e then some e else none
  | .index q i => do
    let t := env.placeTy prog q
    let _ ← declaredMethod prog t "__getitem__"
    guard ((declaredMethod prog t "__setitem__").isNone && !env.refResult prog (.method q "__getitem__" [i]))
    pure (.place (.index q i))
  | _ => none

/-- The statements that the statement `s` stands for when it gives a variable or
another place a whole value by a transfer: a hidden variable, the `n`th, takes the
value and is moved. The setter of a struct takes the value as an argument, which
moves nothing more, and so does a name that keeps nothing. -/
def movedLines? (prog : Program) (env : TyEnv) (n : Nat) (s : Stmt) : Option (List Stmt) :=
  let x := movedValue ++ toString n
  match s with
  | .decl y t (some (.transfer (.deref m e))) =>
    if m != movedValue then none
    else if y == "_" then some [.decl y t (some e)]
    else some [.decl x .unknown (some e), .decl y t (some (.transfer (.var x)))]
  | .assign p (.transfer (.deref m e)) =>
    let sets := match p with
      | .index q _ => (declaredMethod prog (env.placeTy prog q) "__setitem__").isSome
      | _ => false
    if m != movedValue then none
    else if sets then some [.assign p e]
    else some [.decl x .unknown (some e), .assign p (.transfer (.var x))]
  | _ => none

end MojoGrimoire.Parse
