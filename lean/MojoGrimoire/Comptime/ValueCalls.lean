import MojoGrimoire.Comptime.Expression

/-!
Calls of values: of a closure, and of a value of a function type (#937).

A closure takes, beside its arguments, the variables that it refers to. One
with parameters in brackets gets them where it is called.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the value at the place `p` is a closure with parameters in
brackets. -/
def isOpenClosure (sc : Scope) (p : Place) : M Bool := do
  if (← get).closures.isEmpty then return false
  match ← typeOf sc (.place p) with
  | some (.struct s) => pure (signature? (← get).source (s ++ ".__call__")).isSome
  | _ => pure false

/-- Calls the value at the place `p`, a closure or one of a function type, with
`brackets` in brackets. A closure takes the variables that it refers to
too. -/
def callValueAt (r : Reader) (sc : Scope) (p : Place) (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  let args ← ownArgs sc (typeOf sc (.place p)) (← args.mapM (r.expr sc))
  if ← isOpenClosure sc p then
    if let some (.struct s) ← typeOf sc (.place p) then
      let m ← methodOpen r sc s "__call__" "" (some (.place p)) brackets (args ++ (← hiddenArgs (s ++ ".__call__")))
      return .method p m (args ++ (← hiddenArgs (s ++ "." ++ m)))
  let more ← valueArgs sc p
  let named := args.any fun e => (splitKeyword e).1.isSome
  if named then if let some (.struct _) ← typeOf sc (.place p) then
    return .method p "__call__" (args ++ more)
  match p with
  | .var f => pure (.call f (args ++ more))
  | p => pure (if more.isEmpty then .callValue .unknown (.place p) args else .method p "__call__" (args ++ more))

/-- Whether `t` is the type of a closure. -/
def isClosure (t : Ty) : M Bool := do
  let st ← get
  pure (match t with
    | .struct s => (st.closures.lookup s).isSome
    | _ => false)

/-- Calls the value of the expression `c`, which is no place of the program, with
`args`: a function that a `lambda` made, a closure, or a value of a function
type. -/
def callResult (sc : Scope) (t : Ty) (c : Expr) (args : List Expr) : M Expr := do
  match c with
  | .place (.var g) =>
    if (findFun (← get).out g).isSome then return .call g (args ++ (← hiddenArgs g))
  | _ => pure ()
  let args ← ownArgs sc (typeOf sc c) args
  if (← get).closures.isEmpty then return .callValue t c args
  match ← typeOf sc c with
  | some (.struct s) =>
    if ← isClosure (.struct s) then
      let q ← match c with
        | .place q => pure q
        | c => heldPlaceOf c
      return .method q "__call__" (args ++ (← hiddenArgs (s ++ ".__call__")))
  | _ => pure ()
  pure (.callValue t c args)

/-- Whether the struct `s` of the program has a field `m` that is a closure. -/
def closureField? (s m : Name) : M Bool := do
  match (findStruct (← get).out s).bind (·.fields.lookup m) with
  | some t => isClosure t
  | none => pure false

end MojoGrimoire.Comptime
