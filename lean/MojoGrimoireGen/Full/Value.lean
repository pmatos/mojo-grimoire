import MojoGrimoireGen.Full.Functions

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
`mut`, at most once in a statement. A method of a string may follow any
expression that gives one, `(a + b).upper()`.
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
  | d + 1 => do
    if env.optionals.contains (optionalTy t) && (← lift (chance 1 5)) then
      if let some e ← attempt (heldOf env t d) then return e
    if env.features.views && (← lift (chance 1 5)) then
      if let some e ← attempt (viewValue env t) then return e
    if env.features.library && (← lift (chance 1 6)) then
      if let some e ← attempt (libraryValue env t (genE env · d)) then return e
    if env.features.conditionals && (← lift (chance 1 7)) then
      if let some e ← attempt (conditionalOf env t d) then return e
    let calls := if env.features.calls then 2 else 0
    let numbers := if env.features.numbers.isEmpty then 0 else 1
    let traits := if env.traits.isEmpty then 0 else 2
    let strings := if env.features.strings then 1 else 0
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
        (strings, do
          let raises := (← get).raises
          if raises && (← lift (chance 1 3)) then
            return (← readPlace env .string).map fun p => .call "Int" [.place p]
          let some r ← receiver env d | pure none
          if ← lift (chance 1 3) then return some (.method r "count" [← textArg env d])
          pure (some (.method r (← lift (pick textCounts "byte_length")) []))),
        (calls, callOf env .int d),
        (traits, traitCallOf env .int d),
        (2, getterOf env .int)]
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
        (2, getterOf env t)]
    | .bool => orLeaf env t [
        (2, pure none),
        (2 * numbers, do
          let some n ← choose? env.features.numbers | pure none
          let op ← lift (pick [.lt, .le, .gt, .ge, .eq, .ne] .lt)
          let a ← genE env (.num n) d
          let (a, b) ← operands env n a d
          pure (some (.binary op a b))),
        (if env.optionals.isEmpty then 0 else 4, do
          if ← lift (chance 2 3) then return ← optionalTest env
          -- An `Optional` compared with another, or with a value it could hold.
          let some t ← choose? (env.optionals.filter printable) | pure none
          let some p ← readPlace env t | pure none
          let e ← optionalFor env t d (typed := false)
          let op ← lift (pick [.eq, .ne] .eq)
          pure (some (if ← lift (chance 1 4) then .binary op e.1 (.place p) else .binary op (.place p) e.1))),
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
        (2 * strings, do
          let op ← lift (pick [.lt, .le, .gt, .ge, .eq, .ne] .lt)
          let a ← genE env .string d
          let b ← textArg env d
          pure (some (if ← lift (chance 1 3) then .binary op b a else .binary op a b))),
        (strings, do
          let some r ← receiver env d | pure none
          if ← lift (chance 1 2) then
            return some (.method r (← lift (pick ["startswith", "endswith"] "startswith")) [← textArg env d])
          pure (some (.method r (← lift (pick textTests "isupper")) []))),
        (strings, do pure ((← readPlace env .string).map fun p => .unary .not (.place p))),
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
        (2, getterOf env .bool)]
    | .string => orLeaf env t [
        (3, pure none),
        (4, do
          let a ← genE env t d
          let b ← textArg env d
          pure (some (if ← lift (chance 1 3) then .binary .add b a else .binary .add a b))),
        (1, do pure (some (.binary .mul (← genE env t d) (← lift repeatCount)))),
        (3, do
          let u ← lift (pick env.scalars .int)
          pure (some (toText (← genE env u d)))),
        (2, do
          let some r ← receiver env d | pure none
          pure (some (.method r (← lift (pick textMaps "upper")) []))),
        (1, do
          let some r ← receiver env d | pure none
          let old ← textArg env d
          pure (some (.method r "replace" [old, ← textArg env d]))),
        (1, do
          let some r ← receiver env d | pure none
          let fill ← lift (pick [[], [Expr.str "*"], [.str "0"]] [])
          pure (some (.method r (← lift (pick textPads "ascii_rjust")) (.int (← lift (below 12)) :: fill)))),
        (1, do
          -- The elements of a list, with a text between them that is no part of
          -- that list (`join_own_element` in `tests/sweep/string-members/`).
          let lists := env.scalars.eraseDups.map Ty.list
          let some r ← if ← lift (chance 1 2) then receiver env 0 else
            (some ∘ valuePlace) <$> lift textLit | pure none
          let some p ← firstOf (lists.map (readPlace env)) | do
            let es ← lift ((List.range 2).mapM fun _ => textLit)
            return some (.method r "join" [.list .unknown es])
          let c ← get
          let roots (q : Place) := Place.root q :: ((c.var? (Place.root q)).map (·.roots)).getD []
          if (roots r).any (roots p).contains then return none
          pure (some (.method r "join" [.place p]))),
        (1, do
          -- A template in a literal is checked before the program runs.
          let us ← (List.range (← lift (between 1 3))).mapM fun _ => lift (pick env.scalars .int)
          let args ← us.mapM fun u => genE env u (d - 1)
          let template := (← lift (pick texts "a")) ++ "|".intercalate (us.map fun _ => "{}")
          pure (some (.method (valuePlace (.str template)) "format" args))),
        (calls, callOf env t d),
        (traits, traitCallOf env t d),
        (1, transferOf env t),
        (1, copyOf env t),
        (2, getterOf env t)]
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
        (if env.features.comprehensions then 8 else 0, comprehensionOf env u (genE env · d)),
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
      | none => match heldTy? t with
        | some u => orLeaf env t [
            (1, pure none),
            (4, do pure (some (holding t (← genE env u d)))),
            (1, pure (some (.list t []))),
            (2, transferOf env t),
            (1, copyOf env t),
            (calls, callOf env t d)]
        | none => leaf env t env.fuel
termination_by d => (d, 0)

/-- A value of the type `t` out of an optional place that holds or may hold
one: `take()`, `or_else(e)`, also of what a call returns, or `o[]`. -/
def heldOf (env : Env) (t : Ty) (d : Nat) : GC (Option Expr) := do
  firstOf [takeOf t, raisingValue env t, do
    if env.copying t != .implicit then return none
    let made ← if ← lift (chance 1 3) then attempt (callOf env (optionalTy t) d) else pure none
    let some p ← (match made with
      | some e@(.call ..) => pure (some (valuePlace e))
      | _ => readPlace env (optionalTy t)) | pure none
    pure (some (.method p "or_else" [← genE env t d]))]
termination_by (d, 5)

/-- The condition of a conditional expression: a `Bool`, or a string, which
is tested for being empty. -/
def condition (env : Env) (d : Nat) : GC Expr := do
  if env.features.strings && (← lift (chance 1 6)) then
    if let some p ← readPlace env .string then return .place p
  genE env .bool d
termination_by (d, 1)

/-- `a if c else b` of two values of the type `t`, or `o.value() if o else e`
for an optional variable that may hold one. -/
def conditionalOf (env : Env) (t : Ty) (d : Nat) : GC (Option Expr) := do
  if env.copying t == .implicit && (← lift (chance 1 4)) then
    let c ← get
    if let some v ← choose? (c.vars.filter fun v => v.ty == optionalTy t && readable c v) then
      markBusy v.name
      let o := Expr.place (.var v.name)
      let e ← genE env t d
      return some (← lift (pick [conditional o (.place (valueOf (.var v.name))) e,
        conditional (isNone (.var v.name)) e (.place (valueOf (.var v.name)))] e))
  let some c ← readingTest (condition env d) | pure none
  let a ← genE env t d
  let b ← genE env t d
  if a matches .transfer _ && b matches .place _ || a matches .place _ && b matches .transfer _ then return none
  pure (some (conditional c a b))
termination_by (d, 2)

/-- A value where an `Optional` of the type `t` is expected, and whether it
holds one on every path: `None`, a value that it can hold, one of the type
itself, or, where the arms of a conditional expression convert too (`typed`),
one that chooses between a value and `None`. -/
def optionalFor (env : Env) (t : Ty) (d : Nat) (typed : Bool := true) : GC (Expr × Bool) := do
  let u := (heldTy? t).getD .int
  if typed && env.features.conditionals && (← lift (chance 1 4)) then
    if let some c ← attempt (readingTest (condition env d)) then
      let e ← genE env u d
      return (← lift (pick [conditional c e noneLit, conditional c noneLit e] e), false)
  if ← lift (chance 1 5) then return (noneLit, false)
  if ← lift (chance 1 2) then return (← genE env u d, true)
  let e ← genE env t d
  pure (e, surelyHolds (← get) e)
termination_by (d, 2)

/-- The operands of an operator on the number type `n`, one of which is
`a`: the other has the type too, or is a bare literal, which takes it, on
either side. -/
def operands (env : Env) (n : NumTy) (a : Expr) (d : Nat) : GC (Expr × Expr) := do
  let b ← if ← lift (chance 1 3) then lift (numberLit n) else genE env (.num n) d
  if ← lift (chance 1 3) then pure (b, a) else pure (a, b)
termination_by (d, 1)

/-- A string where any string is taken: a bare literal one time in three. -/
def textArg (env : Env) (d : Nat) : GC Expr := do
  if ← lift (chance 1 3) then lift textLit else genE env .string d
termination_by (d, 1)

/-- A string that a method follows: one in a place, or the value of a call or
an operator. -/
def receiver (env : Env) (d : Nat) : GC (Option Place) := do
  if ← lift (chance 1 2) then
    if let some p ← readPlace env .string then return some p
  attempt do
    match ← genE env .string d with
    | .place p => pure (some p)
    | e@(.call ..) | e@(.binary ..) | e@(.method ..) => pure (some (valuePlace e))
    | _ => pure none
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
termination_by (d, 4)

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

/-- `p if c else q` for a `mut` or `ref` parameter of type `t`, which locks
both. -/
def chosenPlace (env : Env) (t : Ty) (d : Nat) (places : Ctx → List (Place × Var)) : GC (Option Expr) := do
  let some (e, vs) ← conditionalPlace t (condition env d) places | pure none
  for v in vs do
    markPassed v
    if v.ty == t then endViews v.name
  pure (some e)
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
  if isView p.ty then return ← viewArg p.ty (genE env · d)
  if env.isArchetype p.ty && (p.conv == .read || p.conv == .owned) then
    if p.conv == .owned then return ← archetypeOf env p.ty
    return (← readPlace env p.ty).map .place
  if p.ty == .string && (p.conv == .read || p.conv == .owned) && (← lift (chance 1 4)) then
    return some (← lift textLit)
  if (heldTy? p.ty).isSome && (p.conv == .read || p.conv == .owned) && (← lift (chance 1 3)) then
    return some (← optionalFor env p.ty d (typed := false)).1
  match p.conv, p.ty with
  | .read, .num _ | .read, .bool | .owned, _ => pure (some (← genE env p.ty d))
  | .read, t => do
    if env.features.conditionals && (← lift (chance 1 5)) then
      if let some (e, vs) ← attempt (conditionalPlace t (condition env d) (readablePlaces env · t)) then
        for v in vs do markBusy v.name
        return some e
    if ← lift (chance 2 3) then
      if let some q ← readPlace env t then return some (.place q)
    pure (some (← genE env t d))
  | .ref, t => do
    if env.features.conditionals && (← lift (chance 1 5)) then
      if let some e ← attempt (chosenPlace env t d fun c => (readablePlaces env c t).filter (passable c ·.2)) then
        return some e
    let c ← get
    let some (q, v) ← choose? ((readablePlaces env c t).filter fun (_, v) => passable c v) | pure none
    markPassed v
    pure (some (.place q))
  | .mutable, t => do
    if env.features.conditionals && (← lift (chance 1 5)) then
      if let some e ← attempt (chosenPlace env t d fun c => (mutablePlaces env c t).filter (passable c ·.2)) then
        return some e
    let c ← get
    let some (q, v) ← choose? ((mutablePlaces env c t).filter fun (_, v) => passable c v) | pure none
    markPassed v
    if v.ty == t then endViews v.name
    pure (some (.place q))
  | _, _ => pure none
termination_by (d, 3)
end

end MojoGrimoireGen.Full
