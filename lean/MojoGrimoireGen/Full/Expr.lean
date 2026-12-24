import MojoGrimoireGen.Full.Numbers
import MojoGrimoireGen.Full.Tuples
import MojoGrimoireGen.Full.Strings
import MojoGrimoireGen.Checksum

/-!
The expressions of the generator over the whole subset (#501). An
expression is generated for a type, a number type, `Bool`, `String`, a struct, a tuple or a list,
where its value is owned: a variable, a field, an element, a call, a
method, a construction, a copy or a transfer. Each production that reads a
variable marks it busy, and each that moves it or passes it `mut` locks it
(`MojoGrimoireGen.Full.Ctx`). A transfer `x^` leaves `x` without a value.
A production that cannot be made here, such as a call whose `mut` argument
has no free place, gives way to one that can: every type has a fallback
that always can, a literal, a construction, or an empty list.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- Lifts a generator into `GC`. -/
def lift {α : Type} (g : G α) : GC α := liftM g

/-- Runs `g`, and undoes what it did to the context when it gives
`none`. -/
def attempt {α : Type} (g : GC (Option α)) : GC (Option α) := do
  let saved ← get
  match ← g with
  | some a => pure (some a)
  | none => set saved; pure none

/-- One of `xs` drawn uniformly, or `none` when it is empty. -/
def choose? {α : Type} (xs : List α) : GC (Option α) := do
  if xs.isEmpty then pure none else pure xs[← lift (below xs.length)]?

/-- A place of type `t` that the statement may read, marked busy. -/
def readPlace (env : Env) (t : Ty) : GC (Option Place) := do
  let some (p, v) ← choose? (readablePlaces env (← get) t) | pure none
  for x in v.name :: v.roots do markBusy x
  pure (some p)

/-- An element `xs[k]` of type `t` of a list that has more than `k`
elements on every path, marked busy. -/
def element (t : Ty) : GC (Option Expr) := do
  let c ← get
  let lists := c.vars.filter fun v => rowTy? v.ty == some t && readable c v && v.minLen > 0
  let some v ← choose? lists | pure none
  let k ← lift (below v.minLen)
  for x in v.name :: v.roots do markBusy x
  pure (some (.place (.index (.var v.name) (.int k))))

/-- `len(xs)` of a list that the statement may read. -/
def lenOf (env : Env) : GC (Option Expr) := do
  let c ← get
  let lists := c.vars.flatMap fun v => if (rowTy? v.ty).isSome then readablePlaces env c v.ty else []
  let some (p, v) ← choose? lists | pure none
  for x in v.name :: v.roots do markBusy x
  pure (some (.call "len" [.place p]))

/-- Moves the value out of a variable of type `t`: `x^`, which leaves `x`
without a value. -/
def transferOf (env : Env) (t : Ty) : GC (Option Expr) := do
  if !env.features.transfers then return none
  let some v ← choose? (movable (← get) t) | pure none
  markLocked v.name
  endViews v.name
  modifyVar v.name fun v => { v with init := false, moved := true, reset := true }
  pure (some (.transfer (.var v.name)))

/-- An explicit copy `p.copy()` of a place of type `t` that can be copied. -/
def copyOf (env : Env) (t : Ty) : GC (Option Expr) := do
  if env.copying t == .none then return none
  let some p ← readPlace env t | pure none
  pure (some (.copy p))

/-- An implicit copy of a place of type `t`, for a type that is copied
implicitly. -/
def implicitOf (env : Env) (t : Ty) : GC (Option Expr) := do
  if env.copying t != .implicit then return none
  let some p ← readPlace env t | pure none
  pure (some (.place p))

/-- A call `p.g()` of a getter that gives a `t`, one that may raise only
where the statement may. -/
def getterOf (env : Env) (t : Ty) : GC (Option Expr) := do
  if !env.features.methods then return none
  let c ← get
  let options := env.structs.flatMap fun si =>
    ((si.getters ++ if c.raises then si.checks else []).filter (·.2.2 == t)).flatMap fun (g, _, _) =>
      (readablePlaces env c (.struct si.name)).map fun (p, v) => (p, v, g)
  let some (p, v, g) ← choose? options | pure none
  markBusy v.name
  pure (some (.method p g []))

/-- A value of the type parameter `t`: one moved out of a variable, or
copied, since a body can make no other. -/
def archetypeOf (env : Env) (t : Ty) : GC (Option Expr) := do
  let gs := [implicitOf env t, copyOf env t]
  if !(match t with | .struct s => (env.struct? s).any (·.owned) | _ => false) then return none
  match ← attempt (transferOf env t) with
  | some e => pure (some e)
  | none => match gs[← lift (below 2)]? with
    | some g => match ← attempt g with
      | some e => pure (some e)
      | none => copyOf env t
    | none => pure none

/-- The first of `gs` that gives something, tried in a random order. -/
def firstOf {α : Type} (gs : List (GC (Option α))) : GC (Option α) := do
  let rec go : Nat → List (GC (Option α)) → GC (Option α)
    | 0, _ | _, [] => pure none
    | n + 1, gs => do
      let i ← lift (below gs.length)
      match gs[i]? with
      | some g => match ← attempt g with
        | some a => pure (some a)
        | none => go n (gs.eraseIdx i)
      | none => pure none
  go gs.length gs

/-- The value of type `t` that is always possible: a literal, an empty
list, or a construction of such values. A struct's fields are of structs
declared before it, or tuples, so `Env.fuel` is enough. -/
def defaultValue (env : Env) (t : Ty) : Nat → Expr
  | 0 => .int 0
  | fuel + 1 => match t with
    | .int => .int 0
    | .num n => convert n (.int 0)
    | .bool => .bool false
    | .string => toText (.str "")
    | .list u => .list (.list u) []
    | .struct s => match env.struct? s with
      | some si => .call s (si.fields.map fun (_, ft) => defaultValue env ft fuel)
      | none => .int 0
    | t => match elemTys? t with
      | some ts => tupleLit (ts.map fun et => defaultValue env et fuel)
      | none => if (heldTy? t).isSome || (pairTys? t).isSome then .list t [] else .int 0

/-- The elements `es` of the types `ts`, of which the last is a value of its
own when all of them are places. -/
def withValue (env : Env) (ts : List Ty) (es : List Expr) : List Expr :=
  if !es.isEmpty && es.all (· matches .place _) then
    es.dropLast ++ [defaultValue env (ts.getLast?.getD .int) env.fuel]
  else es

mutual
/-- A value of the type `t` whose shape nests at most `fuel` structs deep:
a literal, a variable, or a construction whose arguments are such values. -/
def leaf (env : Env) (t : Ty) : Nat → GC Expr
  | 0 => pure (defaultValue env t env.fuel)
  | fuel + 1 => do
    let found ← match t with
      | .int => firstOf [readPlace env .int |>.map (·.map .place), element .int, lenOf env,
          do pure (some (.int (← lift Scalar.intLit)))]
      | .num n => firstOf [readPlace env t |>.map (·.map .place),
          readPlace env t |>.map (·.map .place), element t,
          do pure (some (convert n (← lift (numberLit n))))]
      | .bool => firstOf [readPlace env .bool |>.map (·.map .place), element .bool,
          do pure (some (.bool (← lift (chance 1 2))))]
      | .string => firstOf [readPlace env t |>.map (·.map .place), element t, transferOf env t,
          do pure (some (← lift typedText)), do pure (some (toText (← leaf env .int fuel)))]
      | .struct _ => firstOf [transferOf env t, implicitOf env t, copyOf env t,
          do pure (some (← construct env t fuel))]
      | .list _ => firstOf [transferOf env t, copyOf env t]
      | _ => match elemTys? t with
        | some ts => firstOf [transferOf env t, implicitOf env t, copyOf env t,
            do pure (some (tupleLit (withValue env ts (← leaves env ts fuel))))]
        | none => match heldTy? t with
          | some u => firstOf [transferOf env t, implicitOf env t, copyOf env t,
              do pure (some (.list t [← leaf env u fuel]))]
          | none => pure none
    match found with
    | some e => pure e
    | none => pure (defaultValue env t env.fuel)

/-- A construction `S(e₁, …)` of the struct `t`, its arguments leaves. -/
def construct (env : Env) (t : Ty) : Nat → GC Expr
  | 0 => pure (defaultValue env t env.fuel)
  | fuel + 1 => do
    let .struct s := t | pure (defaultValue env t env.fuel)
    let some si := env.struct? s | pure (defaultValue env t env.fuel)
    let args ← leaves env (si.fields.map (·.2)) fuel
    pure (.call s args)

/-- One leaf for each of the types `ts`. -/
def leaves (env : Env) (ts : List Ty) (fuel : Nat) : GC (List Expr) :=
  match ts with
  | [] => pure []
  | t :: rest => do
    let e ← leaf env t fuel
    pure (e :: (← leaves env rest fuel))
end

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

end MojoGrimoireGen.Full
