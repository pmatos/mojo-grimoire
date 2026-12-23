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
  | none => leaf env t env.fuel

/-- A place of an integer type that the program uses, or a floating-point
one when `floats` holds. -/
def numberPlace (env : Env) (floats : Bool) : GC (Option Place) := do
  let types := env.features.numbers.filter fun n => floats || n.isInt
  let some n ← choose? types | pure none
  readPlace env (.num n)

/-- An operation on a place of type `Int` that the program has only when it
draws number types: a bitwise one, or one whose right operand is guarded
(`guardedOp`). Its left operand is never a literal, which would make it an
operation on exact numbers. -/
def intOperation (env : Env) : GC (Option Expr) := do
  let some p ← readPlace env .int | pure none
  if ← lift (chance 1 3) then
    let some q ← readPlace env .int | pure none
    pure (some (.binary (← lift (pick [.bitAnd, .bitOr, .bitXor] .bitAnd)) (.place p) (.place q)))
  else
    let (op, e) ← lift (guardedOp .int true)
    pure (some (.binary op (.place p) e))

/-- The functions that the statement may call: one that is declared
`raises` only where an error may leave. -/
def callable (env : Env) (c : Ctx) : List FInfo :=
  (env.funs.filter fun fi => !fi.raises || c.raises).flatMap env.instances

/-- A call of the function or instance `fi`, whose type argument is
sometimes written when there is one, `f[S](…)`. -/
def callExpr (fi : FInfo) (args : List Expr) : GC Expr := do
  match fi.typeArgs with
  | [s] => if ← lift (chance 1 3) then
      return .callValue .unknown (.place (.index (.var fi.name) (.place (.var s)))) args
  | _ => pure ()
  pure (.call fi.name args)

mutual
/-- An expression of the type `t`, at most `d` levels deep. -/
def genE (env : Env) (t : Ty) : Nat → GC Expr
  | 0 => leaf env t env.fuel
  | d + 1 =>
    let calls := if env.features.calls then 2 else 0
    let numbers := if env.features.numbers.isEmpty then 0 else 1
    let traits := if env.traits.isEmpty then 0 else 2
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
        (numbers, do
          let some p ← numberPlace env false | pure none
          pure (some (convert (.int .int) (.place p)))),
        (numbers, intOperation env),
        (calls, callOf env .int d),
        (traits, traitCallOf env .int d),
        (1, getterOf env .int)]
    | .num n => orLeaf env t [
        (3, pure none),
        (5, do
          let op ← lift (pick (closedOps n) .add)
          let a ← genE env t d
          let (a, b) ← operands env n a d
          pure (some (.binary op a b))),
        (2, do
          let .int k := n | pure none
          let a ← genE env t d
          let (op, b) ← lift (guardedOp k (a matches .place _))
          pure (some (.binary op a b))),
        (1, do
          let op ← lift (pick (unaryOps n) .neg)
          pure (some (.unary op (← genE env t d)))),
        (2, do
          -- A conversion of a value of another type: a `Bool` converts to
          -- integers alone, and a floating-point number to no integer.
          if n.isInt && (← lift (chance 1 6)) then return some (convert n (← genE env .bool d))
          if ← lift (chance 1 3) then return some (convert n (← genE env .int d))
          let some p ← numberPlace env n.isFloat | pure none
          pure (some (convert n (.place p)))),
        (calls, callOf env t d),
        (traits, traitCallOf env t d),
        (1, getterOf env t)]
    | .bool => orLeaf env t [
        (2, pure none),
        (2 * numbers, do
          let some n ← choose? env.features.numbers | pure none
          let op ← lift (pick [.lt, .le, .gt, .ge, .eq, .ne] .lt)
          let a ← genE env (.num n) d
          let (a, b) ← operands env n a d
          pure (some (.binary op a b))),
        (if env.tuples.isEmpty then 0 else 1, do
          -- A tuple of scalars compared with another, a place or a literal.
          let some t ← choose? (env.tuples.filter printable) | pure none
          let some p ← readPlace env t | pure none
          let ts := (elemTys? t).getD []
          let b ← match ← if ← lift (chance 1 2) then readPlace env t else pure none with
            | some q => pure (.place q)
            | none => do pure (tupleLit (withValue env ts (← ts.mapM fun et => genE env et d)))
          let op ← lift (pick [.lt, .le, .gt, .ge, .eq, .ne] .eq)
          pure (some (.binary op (.place p) b))),
        (4, do
          let op ← lift (pick [.lt, .le, .gt, .ge, .eq, .ne] .lt)
          let a ← genE env .int d
          let b ← genE env .int d
          pure (some (.binary op a b))),
        (2, do
          let op ← lift (pick [.and, .or] .and)
          -- A left operand that reads no variable may decide the value alone,
          -- and then the compiler takes the right one for dead code
          -- (`tests/sweep/destruction/u_const_and_or`): it goes right.
          let reads (c : Ctx) := c.busy.length + c.locked.length
          let before := reads (← get)
          let a ← genE env .bool d
          let fixed := reads (← get) == before
          let b ← genE env .bool d
          pure (some (if fixed then .binary op b a else .binary op a b))),
        (1, do pure (some (.unary .not (← genE env .bool d)))),
        (calls, callOf env .bool d),
        (traits, traitCallOf env .bool d),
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
          if env.copying t == .none then return none
          let some p ← readPlace env t | pure none
          pure (some (.listInit u [.place p]))),
        (calls, callOf env t d)]
    | _ => match elemTys? t with
      | some ts => orLeaf env t [
          (1, pure none),
          (4, do pure (some (tupleLit (withValue env ts (← ts.mapM fun et => genE env et d))))),
          (2, transferOf env t),
          (1, copyOf env t),
          (calls, callOf env t d)]
      | none => leaf env t env.fuel
termination_by d => (d, 0)

/-- The operands of an operator on the number type `n`, one of which is
`a`: the other has the type too, or is a bare literal, which takes it, on
either side. -/
def operands (env : Env) (n : NumTy) (a : Expr) (d : Nat) : GC (Expr × Expr) := do
  let b ← if ← lift (chance 1 3) then lift (numberLit n) else genE env (.num n) d
  if ← lift (chance 1 3) then pure (b, a) else pure (a, b)
termination_by (d, 1)

/-- A call of a function declared so far whose result is `t`, with an
argument for each parameter, or `none` when no such function can be
called here. -/
def callOf (env : Env) (t : Ty) (d : Nat) : GC (Option Expr) := do
  let c ← get
  let some fi ← choose? ((callable env c).filter (·.result == t)) | pure none
  let args ← fi.params.mapM fun p => genArg env p d
  let some args := args.mapM id | pure none
  pure (some (← callExpr fi args))
termination_by (d, 2)

/-- A call `p.m(e)` or `S.m(e)` of a method that a struct or type parameter
has from a trait and that gives a `t`. -/
def traitCallOf (env : Env) (t : Ty) (d : Nat) : GC (Option Expr) := do
  let c ← get
  let options := env.structs.flatMap fun si =>
    (si.methods.filter fun m => m.result == t && (!m.raises || c.raises)).flatMap fun m =>
      match m.receiver with
      | .read => (readablePlaces env c (.struct si.name)).map fun (p, v) => (p, some v, m)
      | .static => [(.var si.name, none, m)]
      | .mutable => []
  let some (p, v?, m) ← choose? options | pure none
  if let some v := v? then for x in v.name :: v.roots do markBusy x
  pure (some (.method p m.name [← genE env m.arg d]))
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
  if env.isArchetype p.ty && (p.conv == .read || p.conv == .owned) then
    if p.conv == .owned then return ← archetypeOf env p.ty
    return (← readPlace env p.ty).map .place
  match p.conv, p.ty with
  | .read, .num _ | .read, .bool | .owned, _ => pure (some (← genE env p.ty d))
  | .read, t => do
    if ← lift (chance 2 3) then
      if let some q ← readPlace env t then return some (.place q)
    pure (some (← genE env t d))
  | .ref, t => do
    let c ← get
    let some (q, v) ← choose? ((readablePlaces env c t).filter fun (_, v) => passable c v) | pure none
    markPassed v
    pure (some (.place q))
  | .mutable, t => do
    let c ← get
    let some (q, v) ← choose? ((mutablePlaces env c t).filter fun (_, v) => passable c v) | pure none
    markPassed v
    pure (some (.place q))
  | _, _ => pure none
termination_by (d, 1)
end

end MojoGrimoireGen.Full
