import MojoGrimoire.Comptime.Foreign
import MojoGrimoire.Comptime.Operators
import MojoGrimoire.Comptime.OpenClosures

/-!
A call of a value whose struct declares a `__call__` with parameters in
brackets (#2047): `f[3](4)` is `f.__call__[3](4)`, and `f(4)` finds the
parameters from its arguments, as a method call does.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The struct of the program, as written, that the value of `p` is one of, when a call of
it runs a method that the struct declares. A closure is none: its call passes
the variables that it refers to as well (`callValueAt`). -/
def calledStruct? (r : Reader) (sc : Scope) (p : Place) : M (Option StructDecl) := do
  if let some m ← r.known sc p then
    if !m.isVariable then return none
  let some (.struct s) ← typeOf sc (.place (← r.place sc p)) | return none
  if ((← get).closures.lookup s).isSome then return none
  -- The declaration is one for all the places that its origins name.
  let s := heldStruct s
  let some sd ← instanceDecl? s (((← get).structs.lookup s).elim s (·.1)) | return none
  pure (if sd.methods.any (baseName ·.name == "__call__") then some sd else none)

/-- Whether the method `m` of the value of `p` is one of a vector that takes parameters in
brackets. A struct of the program may have a method with that name too, and then it
depends on the type of the value. -/
def onVector (r : Reader) (sc : Scope) (p : Place) (m : Name) : M Bool := do
  if !(vectorParameters ++ laneMoves).contains m then return false
  if !(← isOpenMethod m) then return true
  let some t ← typeOf sc (.place (← r.place sc p)) | return false
  let .struct s := t | return true
  let s := heldStruct s
  pure ((← instanceDecl? s (((← get).structs.lookup s).elim s (·.1))).isNone)

/-- The fields of a type of the library whose values have a type that the program chose: those of an entry
of a dictionary. -/
def entryFields : List Name := ["key", "value"]

/-- The place, the brackets and the arguments of the method call that the call
`e` of a value stands for, when some `__call__` of the program has parameters
in brackets. A subscript of a value is one, if its struct has a getter, and
else gives the parameters. -/
def calledValue? (r : Reader) (sc : Scope) (e : Expr) :
    M (Option (Place × List BracketArg × List Expr)) := do
  if !(← isOpenMethod "__call__") then return none
  -- A closure is called with its brackets (`callValueAt`).
  match e with
  | .callValue _ c _ =>
    let q := (bracketsAfter? c).map (·.1)
    if ((q.map Expr.place).getD c) matches .place (.deref _ (.call "$lambda" _)) | .call "$lambda" _ then return none
    if let some q := q then if (← openClosure? r sc q).isSome then return none
  | _ => pure ()
  let given (q : Place) (brackets : List BracketArg) (args : List Expr) := do
    let some sd ← calledStruct? r sc q | return none
    pure (if sd.methods.any (baseName ·.name == "__getitem__") then none else some (q, brackets, args))
  let whole (p : Place) (args : List Expr) := do
    pure ((← calledStruct? r sc p).map fun _ => (p, [], args))
  let isVar (x : Name) : Bool := (sc.names.lookup x).any (·.isVariable)
  match e with
  | .call f args => match bracketed? (.var f) with
    | some (g, brackets) => if isVar g then given (.var g) brackets args else pure none
    | none => if isVar f then whole (.var f) args else pure none
  | .callValue _ (.place p) args => match p with
    | .var x => if isVar x then whole p args else pure none
    | .index q i =>
      if let .var x := q then if !isVar x then return none
      -- `v.m[T](x)` is a call of a method, whose brackets are no index: what is wrong with this
      -- reading is no error of the program.
      let read := do
        match ← given q (indexArgs i) args with
        | some call => pure (some call)
        | none => whole p args
      match read.run (← get) with
      | .ok (call, st) => set st; pure call
      | .error _ => pure none
    | .field .. => pure none
    | p => whole p args
  | .callValue _ c args => whole (.deref "$refCalled" c) args
  -- `v.f(x)` calls the value in the field `f`, if the type of `v` has one: a method `f` has no such type.
  | .method p f args =>
    if !entryFields.contains f && !(← get).source.structs.any (·.fields.any (·.1 == f)) then return none
    match (whole (.field p f) args).run (← get) with
    | .ok (some call, st) => set st; pure (some call)
    | _ => pure none
  | _ => pure none

end MojoGrimoire.Comptime
