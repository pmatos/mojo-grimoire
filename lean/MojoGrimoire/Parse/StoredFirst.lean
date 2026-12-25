import MojoGrimoire.Parse.Keywords

/-!
The assignment `s[i, j] = v` whose value first takes the type that the getter
gives (#1740).

`v` is converted twice: to the type that `__getitem__` gives for the same
indices, and then, as an argument, to the type of the last parameter of
`__setitem__`. A value that the first conversion does not take is an error,
even when the setter would take it. Where the two types are the same, or the
place holds each index for one getter and one setter, nothing has to be done.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The callee that stands for an assignment whose value first takes the type
that the getter gives. Its arguments are the value, in a list of that type,
the call of the setter, the place, and the indices. -/
def storesCall : Name := "$stores"

/-- The assignment of `e` to the subscript of `q` with the indices `args`, by
one of the `setters` once `e` has the type that the getter gives; none when it
has this type, and each setter that could run takes it, or when the type is not
known. -/
def storedFirst? (prog : Program) (env : TyEnv) (q : Place) (args : List Expr) (setters : List Callee)
    (e : Expr) : Option Stmt := do
  let value ← setters.head?.bind (·.params.getLast?)
  let get := bindMethod prog env q "__getitem__" args
  let t ← (inferExpr prog env .unknown get).2
  guard (t != .unknown && !env.refResult prog get)
  guard ((inferExpr prog env .unknown e).2 != some t || setters.any fun c => c.params.getLast?.any (·.1.ty != t))
  let given := args ++ [keywordArg value.2.name e]
  pure (.expr (.call storesCall (.list t [e] :: bindMethod prog env q "__setitem__" given :: .place q :: given)))

/-- The type, the value, the place, the indices and the name of the setter's
last parameter of an assignment that `storedFirst?` gives. -/
def storesParts? : Expr → Option (Ty × Expr × Place × List Expr × Name)
  | .call f (.list t [e] :: _ :: .place q :: given) => do
    guard (f == storesCall)
    let value ← (← given.getLast?) |> splitKeyword |>.1
    pure (t, e, q, given.dropLast, value)
  | _ => none

/-- The statement `s`, or the call of the setter alone when it is an assignment
that `storedFirst?` gives. -/
def storesAlone : Stmt → Stmt
  | .expr (.call f args) => .expr (if f == storesCall then args.getD 1 (.call f args) else .call f args)
  | s => s

end MojoGrimoire.Parse
