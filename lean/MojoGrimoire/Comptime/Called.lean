import MojoGrimoire.Comptime.Foreign

/-!
A call of a value whose struct declares a `__call__` with parameters in
brackets (#2047): `f[3](4)` is `f.__call__[3](4)`, and `f(4)` finds the
parameters from its arguments, as a method call does.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether some method of the program named `m` has parameters in brackets.
-/
def isOpenMethod (m : Name) : M Bool := do
  let p := (← get).source
  let ends (key : Name) := ((key.splitOn "#").headD "").endsWith ("." ++ m)
  pure (p.signatures.any (ends ·.1) || p.generics.any (ends ·.1))

/-- The struct of the program, as written, that the value of `p` is one of, when a call of
it runs a method that the struct declares. A closure is none: its call passes
the variables that it refers to as well (`callValueAt`). -/
def calledStruct? (r : Reader) (sc : Scope) (p : Place) : M (Option StructDecl) := do
  if let some m ← r.known sc p then
    if !(m matches .dynamic) then return none
  let some (.struct s) ← typeOf sc (.place (← r.place sc p)) | return none
  if ((← get).closures.lookup s).isSome then return none
  let some sd ← sourceStruct? ((decodeInstance s).elim s (·.1)) | return none
  pure (if sd.methods.any (baseName ·.name == "__call__") then some sd else none)

/-- The place, the brackets and the arguments of the method call that the call
`e` of a value stands for, when some `__call__` of the program has parameters
in brackets. A subscript of a value is one, if its struct has a getter, and
else gives the parameters. -/
def calledValue? (r : Reader) (sc : Scope) (e : Expr) :
    M (Option (Place × List BracketArg × List Expr)) := do
  if !(← isOpenMethod "__call__") then return none
  let given (q : Place) (brackets : List BracketArg) (args : List Expr) := do
    let some sd ← calledStruct? r sc q | return none
    pure (if sd.methods.any (baseName ·.name == "__getitem__") then none else some (q, brackets, args))
  let whole (p : Place) (args : List Expr) := do
    pure ((← calledStruct? r sc p).map fun _ => (p, [], args))
  let isVar (x : Name) : Bool := (sc.names.lookup x) matches some .dynamic
  match e with
  | .call f args => match bracketed? (.var f) with
    | some (g, brackets) => if isVar g then given (.var g) brackets args else pure none
    | none => if isVar f then whole (.var f) args else pure none
  | .callValue _ (.place p) args => match p with
    | .var x => if isVar x then whole p args else pure none
    | .index q i =>
      if let .var x := q then if !isVar x then return none
      match ← given q [(none, i)] args with
      | some call => pure (some call)
      | none => whole p args
    | .field .. => pure none
    | p => whole p args
  | .callValue _ c args => whole (.deref "$refCalled" c) args
  | _ => pure none

end MojoGrimoire.Comptime
