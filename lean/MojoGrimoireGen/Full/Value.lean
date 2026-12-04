import MojoGrimoireGen.Full.Expr

/-!
Expressions of every type of the subset, nested at most a given depth
(#501): the operators of the scalar fragment, calls of the functions
declared so far with an argument for each convention, getters, and the
values of `MojoGrimoireGen.Full.Expr`.

An argument is generated for its parameter's convention: a `read` struct
or list a place, which is borrowed, or a temporary; a `ref` one a place; a
`mut` one a place whose root may change and is free in the statement,
which it locks; a `var` one an owned value, a copy, a construction or a
transfer. The checksum's accumulator `h` is passed to every function as
`mut`, at most once in a statement.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- One of the generators `gs`, drawn by weight, or the leaf of type `t`
when the one drawn cannot make an expression here. -/
def orLeaf (env : Env) (t : Ty) (gs : List (Nat × GC (Option Expr))) : GC Expr := do
  let g ← lift (weighted (gs.map fun (w, g) => (w, pure g)) (pure (pure none)))
  match ← attempt g with
  | some e => pure e
  | none => leaf env t (env.structs.length + 1)

mutual
/-- An expression of the type `t`, at most `d` levels deep. -/
def genE (env : Env) (t : Ty) : Nat → GC Expr
  | 0 => leaf env t (env.structs.length + 1)
  | d + 1 =>
    let calls := if env.features.calls then 2 else 0
    match t with
    | .int => orLeaf env t [
        (3, pure none),
        (4, do
          let op ← lift (pick [.add, .sub, .mul] .add)
          let a ← genE env .int d
          let b ← genE env .int d
          pure (some (Scalar.arith op a b))),
        (1, do
          let op ← lift (pick [.floorDiv, .mod] .floorDiv)
          let a ← genE env .int d
          pure (some (Scalar.arith op a (.int (← lift Scalar.divisor))))),
        (1, do pure (some (Scalar.neg (← genE env .int d)))),
        (calls, callOf env .int d),
        (1, getterOf env .int)]
    | .bool => orLeaf env t [
        (2, pure none),
        (4, do
          let op ← lift (pick [.lt, .le, .gt, .ge, .eq, .ne] .lt)
          let a ← genE env .int d
          let b ← genE env .int d
          pure (some (.binary op a b))),
        (2, do
          let op ← lift (pick [.and, .or] .and)
          let a ← genE env .bool d
          let b ← genE env .bool d
          pure (some (.binary op a b))),
        (1, do pure (some (.unary .not (← genE env .bool d)))),
        (calls, callOf env .bool d),
        (1, getterOf env .bool)]
    | .struct s => orLeaf env t [
        (2, pure none),
        (3, do
          let some si := env.struct? s | pure none
          let args ← si.fields.mapM fun (_, ft) => genE env ft d
          pure (some (.call s args))),
        (2, transferOf env t),
        (1, copyOf env t),
        (calls, callOf env t d)]
    | .list u => orLeaf env t [
        (1, pure none),
        (2, transferOf env t),
        (2, copyOf env t),
        (1, do
          let some p ← readPlace env t | pure none
          pure (some (.listInit u [.place p]))),
        (calls, callOf env t d)]
    | _ => leaf env t (env.structs.length + 1)
termination_by d => (d, 0)

/-- A call of a function declared so far whose result is `t`, with an
argument for each parameter, or `none` when no such function can be
called here. -/
def callOf (env : Env) (t : Ty) (d : Nat) : GC (Option Expr) := do
  let some fi ← choose? (env.funs.filter (·.result == t)) | pure none
  let args ← fi.params.mapM fun p => genArg env p d
  pure ((args.mapM id).map (.call fi.name ·))
termination_by (d, 2)

/-- An argument for the parameter `p`, or `none` when no place fits a
`mut` or `ref` one here. -/
def genArg (env : Env) (p : Param) (d : Nat) : GC (Option Expr) := do
  if p.name == accName then
    -- The checksum's accumulator, which no other part of the statement
    -- reads, but which another call in it may pass.
    let c ← get
    if c.busy.contains accName || c.locked.contains accName then return none
    markLocked accName
    return some (.place acc)
  match p.conv, p.ty with
  | .read, .int | .read, .bool | .owned, _ => pure (some (← genE env p.ty d))
  | .read, t => do
    if ← lift (chance 2 3) then
      if let some q ← readPlace env t then return some (.place q)
    pure (some (← genE env t d))
  | .ref, t => do
    let c ← get
    let some (q, v) ← choose? ((readablePlaces env c t).filter fun (_, v) => lockable c v) | pure none
    markLocked v.name
    pure (some (.place q))
  | .mutable, t => do
    let some (q, v) ← choose? (mutablePlaces env (← get) t) | pure none
    markLocked v.name
    pure (some (.place q))
  | _, _ => pure none
termination_by (d, 1)
end

end MojoGrimoireGen.Full
