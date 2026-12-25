import MojoGrimoireGen.Full.Functions

/-!
The dictionaries of the generator over the whole subset (#2046, #1770).

A program draws one or two types `Dict[K, V]`: a key is an `Int`, another
integer, a `String` or a `Bool`, and a value a scalar, or a struct, a tuple
or an `Optional` of the program that can be copied. The keys come from a few
values, so that a lookup often finds one and a store often replaces one. A
dictionary is a variable, an argument or a result, with literals,
comprehensions, `m[k] = v`, `get`, `pop` and `setdefault` with a default,
`in`, `==`, `update`, `|`, `copy`, `clear`, `len`, and loops over the keys, the
values and the pairs. `m[k]` itself stands only where an error may leave,
since a key may be missing.

Left out, because the model is behind on them (`tests/sweep/dict/`): `find`,
a reference to a value, `==` with a literal, keys that are tuples or lists,
and a literal as an argument when the end of its values shows
(`la_*`).
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- A key of the type `t`, one of a few: a literal, or what a variable holds
taken modulo a small number. `typed` asks for a value that has the type
wherever it stands. -/
def keyOf (env : Env) (t : Ty) (typed : Bool := false) : GC Expr := do
  match t with
  | .int => do
    if ← lift (chance 1 3) then
      if let .place p ← leaf env .int env.fuel then return .binary .mod (.place p) (.int 4)
    pure (.int (← lift (below 5)))
  | .num n => do
    let k := Expr.int (← lift (below 5))
    pure (if typed || (← lift (chance 1 2)) then convert n k else k)
  | .string => do
    if ← lift (chance 1 4) then return toText (.int (← lift (below 3)))
    if ← lift (chance 1 5) then if let some p ← readPlace env .string then return .place p
    let k := Expr.str (← lift (pick ["a", "b", "key", "a longer text used as a key"] "a"))
    pure (if typed then toText k else k)
  | _ => leaf env t env.fuel

/-- The key and the value types of the dictionaries that the statement may
read, with their variables. -/
def dictsOf (c : Ctx) : List (Var × Ty × Ty) := c.vars.filterMap fun v =>
  (pairTys? v.ty).bind fun (k, u) => if readable c v then some (v, k, u) else none

/-- Whether the statement may store into the dictionary `v`, or remove from
it. -/
def storable (c : Ctx) (v : Var) : Bool := v.mutable && !v.frozen && lockable c v && !gone c v

/-- Whether `m[k]` may stand for a key of the type `k`. The model is behind on
how the error of a missing key names `UInt8` and the like (`h_errname_types` in
`tests/sweep/dict/`). -/
def mayMiss (k : Ty) : Bool := k matches .int | .bool | .string

/-- `k in m` or `k not in m` for a dictionary, or `x in xs` for a list of
scalars; or `m == n` for two dictionaries of scalars. -/
def containedIn (env : Env) : GC (Option Expr) := do
  let c ← get
  let f ← lift (pick ["$in", "$in", "$notin"] "$in")
  let inDict : GC (Option Expr) := do
    let some (v, k, _) ← choose? (dictsOf c) | pure none
    markBusy v.name
    pure (some (.call f [← keyOf env k (typed := true), .place (.var v.name)]))
  let inList : GC (Option Expr) := do
    let some u ← choose? env.scalars | pure none
    let some p ← readPlace env (.list u) | pure none
    pure (some (.call f [← leaf env u env.fuel, .place p]))
  let same : GC (Option Expr) := do
    let some (_, k, u) ← choose? ((dictsOf c).filter (isScalar ·.2.2)) | pure none
    let some p ← readPlace env (dictTy k u) | pure none
    let some q ← readPlace env (dictTy k u) | pure none
    pure (some (.binary (← lift (pick [.eq, .ne] .eq)) (.place p) (.place q)))
  firstOf [inDict, inDict, inList, same]

/-- A value of the type `t` out of a dictionary: `m.get(k, e)`, `m.pop(k, e)`,
`m.setdefault(k, e)`, `m[k]` where it may raise, or `m.get(k)` for an `Optional`; or `len(m)`. -/
def dictValue (env : Env) (t : Ty) (value : Ty → GC Expr) : GC (Option Expr) := do
  let c ← get
  if t == .int && (← lift (chance 1 3)) then
    let some (v, _) ← choose? (dictsOf c) | return none
    markBusy v.name
    return some (.call "len" [.place (.var v.name)])
  if t == .bool && (← lift (chance 1 2)) then return ← containedIn env
  if let some u := heldTy? t then
    if ← lift (chance 1 2) then
      let some (v, k, _) ← choose? ((dictsOf c).filter (·.2.2 == u)) | return none
      markBusy v.name
      return some (.method (.var v.name) "get" [← keyOf env k])
  let some (v, kt, _) ← choose? ((dictsOf c).filter (·.2.2 == t)) | pure none
  let kind ← lift (below 5)
  if kind == 0 && storable c v then
    markLocked v.name
    let k ← keyOf env kt
    let m := if env.copying t == .implicit && (← lift (chance 1 2)) then "setdefault" else "pop"
    return some (.method (.var v.name) m [k, ← value t])
  markBusy v.name
  let k ← keyOf env kt
  if kind < 3 && c.raises && mayMiss kt && env.copying t == .implicit then return some (.place (.index (.var v.name) k))
  pure (some (.method (.var v.name) "get" [k, ← value t]))

/-- The literal `{k: e, …}` of the types `k` and `u`, each key with its type.
`keyed` turns `$pairs` into the `$dict` of the parser. -/
def dictLit (env : Env) (k u : Ty) (value : Ty → GC Expr) : GC Expr := do
  let n ← lift (between 1 3)
  let pairs ← (List.range n).mapM fun _ => do pure [← keyOf env k (typed := true), ← value u]
  pure (.call "$pairs" pairs.flatten)

/-- Whether `t` is a type of dictionaries whose values have an end that may
show. -/
def showsEntries (t : Ty) : Bool := (pairTys? t).any (hasParts ·.2)

/-- A dictionary of the type `t`: a literal, an empty one, a copy, a transfer,
or two joined. -/
def dictOf (env : Env) (t : Ty) (value : Ty → GC Expr) : GC (Option Expr) := do
  let some (k, u) := pairTys? t | pure none
  firstOf [do pure (some (← dictLit env k u value)), do pure (some (← dictLit env k u value)),
    if env.features.comprehensions then
      comprehending env value do
        -- A comprehension takes no literal for the type of its keys, and the
        -- model takes a constant for one.
        let known := (← get).consts.map (·.name)
        let k ← match ← keyOf env k (typed := true) with
          | .int n => pure (.call "Int" [.int n])
          | k@(.binary .mod (.place (.var x)) _) => pure (if known.contains x then .call "Int" [k] else k)
          | k => pure k
        pure (.call "$pair" [k, ← value u])
    else pure none,
    copyOf env t, transferOf env t, do
      let some p ← readPlace env t | pure none
      let some q ← readPlace env t | pure none
      pure (some (.binary .bitOr (.place p) (.place q)))]

/-- A statement about a dictionary: a new one, `m[k] = e`, `m[k] += e` where
it may raise, `m.update(e)`, `m |= e`, `m.clear()`, `_ = m.pop(k, e)`, or a
`print` of one. -/
def dictStmt (env : Env) (value : Ty → GC Expr) : GC (Option (List Stmt)) := do
  let some t ← choose? env.dicts | pure none
  let some (k, u) := pairTys? t | pure none
  let c ← get
  let target : GC (Option Var) := do
    let some v ← choose? (c.vars.filter fun v => v.ty == t && readable c v && storable c v) | pure none
    markLocked v.name
    pure (some v)
  let declared : GC (Option (List Stmt)) := do
    let e ← if ← lift (chance 1 5) then pure (.list t []) else dictLit env k u value
    let m ← lift (fresh "d")
    declare { name := m, ty := t, depth := c.depth }
    pure (some [.decl m t (some e)])
  let stored : GC (Option (List Stmt)) := do
    let some v ← target | pure none
    let k ← keyOf env k
    pure (some [.assign (.index (.var v.name) k) (← value u)])
  let added : GC (Option (List Stmt)) := do
    if !c.raises || !mayMiss k || !(u.isNum || u == .string) then return none
    let some v ← target | pure none
    let k ← keyOf env k
    pure (some [.expr (.call "+=" [.place (.index (.var v.name) k), ← value u])])
  let joined : GC (Option (List Stmt)) := do
    let some v ← target | pure none
    let e ← match ← readPlace env t with
      | some p => pure (.place p)
      | none => dictLit env k u value
    pure (some [.expr (← lift (pick [.method (.var v.name) "update" [e], .call "|=" [.place (.var v.name), e]] (.int 0)))])
  let removed : GC (Option (List Stmt)) := do
    let some v ← target | pure none
    if ← lift (chance 1 5) then return some [.expr (.method (.var v.name) "clear" [])]
    let k ← keyOf env k
    pure (some [.discard (.method (.var v.name) "pop" [k, ← value u])])
  let printed : GC (Option (List Stmt)) := do
    if !isScalar u then return none
    let some p ← readPlace env t | pure none
    pure (some [.print [.place p]])
  let g ← lift (weighted [(3, pure declared), (6, pure stored), (2, pure added), (3, pure joined),
    (3, pure removed), (2, pure printed)] (pure declared))
  if c.vars.any fun v => v.ty == t && readable c v then g else declared

end MojoGrimoireGen.Full
