import MojoGrimoireGen.Full.Views

/-!
The library's functions and the list comprehensions of the generator over the
whole subset (#2046, #1824, #1825, #1826).

A call of `min`, `max`, `abs`, `round`, `pow`, `divmod`, `any`, `all`,
`repr`, `hex`, `bin` or `oct` stands wherever a value of its type may, and
`swap` and `sort` are statements. The arguments of `min` and `max` are no
floating-point numbers, of which `0.0` and `-0.0` are equal, and an `any` or
`all` of a view is left out, since the model does not know it (`br_any_view`
in `tests/sweep/functions/`). `divmod` and `pow` take the operands that
`//` and `**` do.

A comprehension `[e for x in xs if c]` is a value of a list type. It runs
over what a `for` does, its names are variables of a loop of their own, and
its condition reads a variable. In the body of a `try` with a handler it
raises nothing, as a loop there.

`enumerate(xs)` ends the references into `xs`, as an `append` does, which the
model does not know (`en_ends_*` in `tests/sweep/iterators/`), so none is in
scope there, and the statement has not read `xs` before, whose element may be
the operand of a call. The `reversed` of a slice is left out for the same
reason (`rv_slice`), as is the `zip` of a list and two slices, whose call the
compiler takes for ambiguous (`zp_two_slices`).
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- Whether `min` and `max` of values of the type `t` are generated. -/
def ordered : Ty → Bool
  | .num n => n.isInt
  | .bool | .string => true
  | t => (elemTys? t).any (·.all fun | .num n => n.isInt | .bool | .string => true | _ => false)

/-- `min` or `max` of two or three values of the type `t`. -/
def extremeOf (t : Ty) (value : Ty → GC Expr) : GC (Option Expr) := do
  if !ordered t then return none
  let es ← (List.range (← lift (pick [2, 2, 3] 2))).mapM fun _ => value t
  pure (some (.call (← lift (pick ["min", "max"] "min")) es))

/-- The quotient and the remainder of a number of the type `t` by a literal,
`divmod(a, 3)`. -/
def quotientOf (t : Ty) (value : Ty → GC Expr) : GC (Option Expr) := do
  let .num n := t | pure none
  if !n.isInt then return none
  let a ← value t
  pure (some (.call "divmod" [a, convert n (.int (← lift (between 2 9)))]))

/-- `swap(p, q)` of two places of one type, or `sort(xs)`. -/
def libraryStmt (env : Env) (types : List Ty) : GC (Option (List Stmt)) := do
  let c ← get
  let free (t : Ty) := (mutablePlaces env c t).filter fun (p, v) =>
    passable c v && !gone c v && !v.kept && !v.pinned && !isView v.ty && (p matches .var _ || !(isList t || (heldTy? t).isSome))
  let swapped : GC (Option (List Stmt)) := do
    let some t ← choose? (types.filter fun t => ((free t).map (·.2.name)).eraseDups.length > 1) | pure none
    let some (p, v) ← choose? (free t) | pure none
    let some (q, w) ← choose? ((free t).filter fun (_, w) => w.name != v.name && !w.roots.contains v.name &&
      !v.roots.contains w.name) | pure none
    let least := min v.minLen w.minLen
    for (p, v) in [(p, v), (q, w)] do
      markPassed v
      endViews v.name
      modifyVar v.name fun u => if p matches .var _ then { u with minLen := least, reset := true } else { u with stored := true }
    pure (some [.expr (.call "swap" [.place p, .place q])])
  let sorted : GC (Option (List Stmt)) := do
    let lists := (.int :: env.scalars).eraseDups.flatMap fun u => free (.list u)
    let some (p, v) ← choose? lists | pure none
    markPassed v
    endViews v.name
    pure (some [.expr (.call (← lift (pick ["sort", "sort", "sort[stable=True]"] "sort")) [.place p])])
  if ← lift (chance 1 2) then swapped else sorted

/-- What a comprehension or a `for` runs over, with the types of the values
that it gives and the lists that it borrows. -/
structure Walk where
  source : Expr
  ty : Ty
  borrowed : List Name := []

/-- A list or a view that a loop borrows, whole or a slice of it. -/
def borrowedWalk (env : Env) (whole : Bool := false) : GC (Option (Walk × Var)) := do
  let c ← get
  let some v ← choose? (c.vars.filter fun v => readable c v && (!whole || isList v.ty) &&
    (rowTy? v.ty).any fun u => env.copying (.list u) != .none) | pure none
  for x in v.name :: v.roots do markBusy x
  let source ← if whole || !env.features.views || (← lift (chance 2 3)) then pure (Expr.place (.var v.name))
    else Prod.fst <$> sliceOf v
  pure (some ({ source, ty := (rowTy? v.ty).getD .int, borrowed := v.name :: v.roots }, v))

/-- A short range. -/
def shortRange : GC Expr := do
  let n ← lift (between 0 4)
  let a ← lift (below 5)
  lift (pick [.call "range" [.int n], .call "range" [.int a, .int (a + n)],
    .call "range" [.int (a + 2 * n), .int a, .int (-2)]] (.call "range" [.int n]))

/-- An iterator of the library: `reversed(…)`, `enumerate(…)` or `zip(…)`. -/
def iteratorWalk (env : Env) : GC (Option Walk) := do
  let one : GC (Option Walk) := do
    if ← lift (chance 1 4) then return some { source := ← shortRange, ty := .int }
    pure ((← borrowedWalk env).map (·.1))
  let back : GC (Option Walk) := do
    if ← lift (chance 1 3) then return some { source := .call "reversed" [← shortRange], ty := .int }
    -- The model is behind on the `reversed` of a slice.
    pure ((← borrowedWalk env true).map fun (w, _) => { w with source := .call "reversed" [w.source] })
  let counted : GC (Option Walk) := do
    let { busy, .. } ← get
    let some w ← if ← lift (chance 1 4) then back else one | pure none
    let whole? : Option Name := match w.source with
      | .place (.var x) | .call "reversed" [.place (.var x)] => some x
      | _ => none
    let c ← get
    if whole?.any fun x => busy.contains x || (c.var? x).any (·.frozen) || !(viewsOf c x).isEmpty then return none
    let start ← lift (pick [[], [], [keywordArg "start" (.int 5)]] [])
    pure (some { w with source := .call "enumerate" (w.source :: start), ty := tupleTy [.int, w.ty] })
  let zipped : GC (Option Walk) := do
    -- `zip` takes no list twice, not even two slices of it.
    let locked := (← get).locked
    let ws ← (List.range (← lift (pick [2, 2, 3] 2))).mapM fun _ => do
      let w := (← one).getD { source := ← shortRange, ty := .int }
      modify fun c => { c with locked := w.borrowed ++ c.locked }
      pure w
    modify fun c => { c with locked }
    let named := (ws.filter (·.source matches .place (.var _))).length
    let ranges := (ws.filter (·.source matches .call "range" _)).length
    if ws.length == 3 && named == 1 && ranges == 0 then return none
    pure (some { source := .call "zip" (ws.map (·.source)), ty := tupleTy (ws.map (·.ty)), borrowed := ws.flatMap (·.borrowed) })
  firstOf [back, counted, counted, zipped]

/-- A comprehension whose last part, the element or the pair that it gives,
`last` makes. `comprehensionOf` gives a list of elements. -/
def comprehending (env : Env) (value : Ty → GC Expr) (last : GC Expr) : GC (Option Expr) := do
  let saved ← get
  let some w ← firstOf [do pure (some { source := ← shortRange, ty := .int }), do pure ((← borrowedWalk env).map (·.1)),
    do pure ((← borrowedWalk env).map (·.1)), iteratorWalk env] | pure none
  let x ← lift (fresh "i")
  let own ← if env.copying w.ty == .implicit then lift (chance 1 3) else pure false
  modify fun c => { c with depth := c.depth + 1, raises := c.raises && !c.caught, leaving := false }
  let names ← match elemTys? w.ty with
    | some ts =>
      if ts.length > 1 && (← lift (chance 2 3)) then ts.mapM fun t => do pure (← lift (fresh "i"), t)
      else pure [(x, w.ty)]
    | none => pure [(x, w.ty)]
  for (y, t) in names do
    declare { name := y, ty := t, mutable := own, pinned := !own, depth := saved.depth + 1, roots := if own then [] else w.borrowed }
  let c? ← if ← lift (chance 1 3) then attempt (readingTest (value .bool)) else pure none
  let last ← last
  let target : Expr := match names with
    | [(y, _)] => .place (.var y)
    | ys => .call tupleCall (ys.map fun (y, _) => .place (.var y))
  let rest := match c? with
    | some c => .call "$when" [c, last]
    | none => last
  modify fun c =>
    let vars := ((restrict saved.vars c.vars).zip saved.vars).map fun (v, p) => { v with init := p.init, minLen := p.minLen }
    { c with depth := saved.depth, raises := saved.raises, leaving := saved.leaving, vars }
  pure (some (.call "$comp" [.call (if own then "$for var" else "$for") [target, w.source, rest]]))

/-- A comprehension that gives a list of elements of the type `u`. -/
def comprehensionOf (env : Env) (u : Ty) (value : Ty → GC Expr) : GC (Option Expr) :=
  comprehending env value do pure (.call "$each" [← value u])

/-- `any(xs)` or `all(xs)` of a list of `Bool`s, numbers or texts, also of a
comprehension. -/
def anyOf (env : Env) (value : Ty → GC Expr) : GC (Option Expr) := do
  let u ← lift (pick (.bool :: .bool :: env.scalars) .bool)
  let e? ← firstOf [do pure ((← readPlace env (.list u)).map .place),
    if env.features.comprehensions then comprehensionOf env u value else pure none]
  let f ← lift (pick ["any", "all"] "any")
  pure (e?.map fun e => .call f [e])

/-- A call of a library function that gives a value of the type `t`. -/
def libraryValue (env : Env) (t : Ty) (value : Ty → GC Expr) : GC (Option Expr) := do
  match t with
  | .num n =>
    let whole : GC (Option Expr) := do
      let some e ← quotientOf t value | pure none
      pure (some (.place (.index (valuePlace e) (.int (← lift (below 2))))))
    let rounded : GC (Option Expr) := do
      let digits ← lift (if n.isInt then pick [[], [.int (-1)], [.int (-2)], [.int 1]] [] else pick [[], [], [.int 1], [.int 2]] [])
      pure (some (.call "round" ((← value t) :: digits)))
    firstOf [extremeOf t value, whole, rounded,
      do pure (some (.call "abs" [← value t])),
      if n.isInt then do
        -- The model computes the `pow` of literals exactly (`pw_literal_rest`).
        let b ← value t
        pure (some (.call "pow" [if (Scalar.literalValue b).isSome then convert n b else b, .int (← lift (below 6))]))
      else pure none]
  | .bool => firstOf [anyOf env value, anyOf env value, extremeOf t value]
  | .string =>
    let shown : GC (Option Expr) := do
      let u ← lift (pick (env.scalars ++ env.tuples.filter printable) .int)
      pure (some (.call "repr" [← value u]))
    let digits : GC (Option Expr) := do
      let u ← lift (pick (env.scalars.filter fun | .num n => n.isInt | _ => false) .int)
      let prefix? ← lift (pick [[], [], [keywordArg "prefix" (.str "-")]] [])
      pure (some (.call (← lift (pick ["hex", "bin", "oct"] "hex")) ((← value u) :: prefix?)))
    firstOf [extremeOf t value, shown, digits]
  | t => match elemTys? t with
    | some [a, b] => if a == b then firstOf [quotientOf a value, extremeOf t value] else extremeOf t value
    | _ => extremeOf t value

end MojoGrimoireGen.Full
