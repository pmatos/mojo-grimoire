import MojoGrimoireGen.Full.Expr

/-!
The optional values of the generator over the whole subset (#1866): the
values of the types `Optional[T]` that a program draws, and what tests and
reads them.

A program draws one type that holds a scalar or a tuple of scalars, which
its structs, tuples and lists may hold in turn, and sometimes one that holds
a struct or a tuple of structs. The value of an `Optional` is a place,
`o.value()`, read, assigned, passed `mut` and bound by `ref` as a field is
(`paths`), where the variable `o` holds one on every path, which
`Var.minLen` says: after an assignment that gives it one, or in the branch
of an `if` that tests for it. Elsewhere only what an empty one allows is
done to it: tests, comparisons, `or_else`, and `o[]`, which raises, where an
error has somewhere to go. `or_else` may follow a call too. It is left out for
a struct or a tuple whose copy only copies its bytes, since the model is
behind on it (`c_orelse_trivial` in `tests/sweep/optional/`).

A loop never empties an `Optional` from outside it that held a value before,
as another iteration may read it.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- The literal `None`. -/
def noneLit : Expr := .place (.var "None")

/-- `Optional[T](e)`, of the type `t`. -/
def holding (t : Ty) (e : Expr) : Expr := .list t [e]

/-- `p is None`, or `p is not None`. -/
def isNone (p : Place) (negated : Bool := false) : Expr :=
  .call (if negated then "$isnot" else "$is") [.place p, noneLit]

/-- Whether the value of `e`, of a type of optional values, holds one on
every path. -/
def surelyHolds (c : Ctx) : Expr → Bool
  | .list _ es => !es.isEmpty
  | .call "$if" [_, a, b] => surelyHolds c a && surelyHolds c b
  | .transfer (.var x) | .copy (.var x) | .place (.var x) => (c.var? x).any (·.minLen > 0)
  | _ => false

/-- Whether the statement may leave the optional variable `v` empty: it is no
variable from outside the loop that held a value before it. -/
def emptiable (c : Ctx) (v : Var) : Bool := v.minLen == 0 || !outside c v

/-- `o.take()` of a variable that holds a value of type `t` on every path,
which leaves it empty. -/
def takeOf (t : Ty) : GC (Option Expr) := do
  let c ← get
  let some v ← choose? (c.vars.filter fun v => v.ty == optionalTy t && v.minLen > 0 && readable c v &&
    lockable c v && replaceable v && unviewed c v && !v.pinned && !v.stays && emptiable c v) | pure none
  markLocked v.name
  modifyVar v.name fun v => { v with minLen := 0, reset := true }
  pure (some (.method (.var v.name) "take" []))

/-- `p[]` of a place that may hold a value of type `t`, where the error of an
empty one has somewhere to go. The error names the type, which the model
spells otherwise for a tuple and for the numbers besides `Int`
(`c_empty_names` in `tests/sweep/optional/`). -/
def raisingValue (env : Env) (t : Ty) : GC (Option Expr) := do
  let named := t matches .struct _ || t == .int || t == .bool || t == .string
  if !named || (elemTys? t).isSome || !(← get).raises || env.copying t != .implicit then return none
  let some p ← readPlace env (optionalTy t) | pure none
  pure (some (.method p "__getitem__" []))

/-- Whether a value of type `t` holds an `Optional` in a field or an element,
looked for `n` types deep. -/
def holdsOptional (env : Env) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => (heldTy? t).isSome || ((elemTys? t).getD (match t with
      | .struct s => ((env.struct? s).map (·.fields.map (·.2))).getD []
      | _ => [])).any (holdsOptional env n)

/-- Whether a copy of a value of type `t` copies its bytes, looked for `n`
types deep: no part of it is a string, a list or a dictionary. -/
def copiesBytes (env : Env) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => isScalar t || match heldTy? t with
    | some u => copiesBytes env n u
    | none => ((elemTys? t).orElse fun _ => match t with
        | .struct s => (env.struct? s).map (·.fields.map (·.2))
        | _ => none).any (·.all (copiesBytes env n))

/-- The value `e` of type `t` for a whole variable. Where `t` holds an
`Optional`, the copy of a place is explicit: the compiler makes an implicit
one even if nothing uses it when copying the type is copying its bytes, as
for an `Optional[Int]`, and the model does not (`cu_optional` in
`tests/sweep/transfers/`). -/
def filling (env : Env) (t : Ty) (e : Expr) : Expr :=
  let owned : Expr → Expr
    | .place p => .copy p
    | e => e
  if !holdsOptional env 4 t || (heldTy? t).isSome then e else match e with
    | .call "$if" [c, a, b] => .call "$if" [c, owned a, owned b]
    | e => owned e

/-- A test of an optional place: whether it holds a value or is empty. -/
def optionalTest (env : Env) : GC (Option Expr) := do
  let some t ← choose? env.optionals | pure none
  let some p ← readPlace env t | pure none
  let o := Expr.place p
  some <$> lift (pick [.unary .not o, isNone p, isNone p true, .binary .eq o noneLit, .binary .ne o noneLit,
    .binary .eq noneLit o] (isNone p))

end MojoGrimoireGen.Full
