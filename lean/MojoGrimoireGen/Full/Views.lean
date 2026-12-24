import MojoGrimoireGen.Full.Conditional
import MojoGrimoire.Core.Slice

/-!
The views of the generator over the whole subset (#2046, #1225): the slices
`xs[a:b]` of a list or of another view, and what reads and changes the
elements through them.

A view is a variable of the type `Span`, or it stands in an expression. Its
elements are places, as those of a list are, read, assigned, passed `mut` and
bound by `ref`, and the list lives until its last use. A bound is a literal
that every length the list can have allows, is left out, or is the remainder
of a variable, so that no slice fails. A use of a whole view in a call counts
as a use of its list, `mut` when it can change the elements, so nothing else
in the statement uses the list (`markPassed`).

A change of the list itself, such as an `append`, ends its views
(`MojoGrimoireGen.Full.State`), and `w = xs[a:b]` may give one a value again.
A function takes a view as `Span[T, _]`, which also takes a list and a
literal, or as `Span[mut=True, T, _]`, whose elements it can change.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- The slice `p[a:b:c]`, of which each part may be left out. -/
def slice (p : Place) (a b : Option Expr) (c : Option Expr := none) : Expr :=
  let mark (e : Option Expr) : SlicePart := if e.isSome then .given else .absent
  .method p (Slice.name ⟨mark a, mark b, mark c⟩) ([a, b, c].filterMap id)

/-- A slice of the list or view `v`, with a length that it has at least. The
variable is not marked. -/
def sliceOf (v : Var) : GC (Expr × Nat) := do
  let n := v.minLen
  let a ← lift (weighted [(2, pure 0), (3, between 0 n)] (pure 0))
  let b ← lift (weighted [(1, pure n), (2, between a n)] (pure n))
  let start ← if a == 0 && (← lift (chance 1 2)) then pure none
    else if ← lift (chance 1 5) then
      -- A start from 0 to `a` that the program computes.
      pure (some (.binary .mod (← startOf) (.int (a + 1))))
    else pure (some (.int a))
  if ← lift (chance 1 3) then return (slice (.var v.name) start none, n - a)
  pure (slice (.var v.name) start (some (.int b)), b - a)
where
  /-- An `Int` variable, or else a literal. -/
  startOf : GC Expr := do
    let c ← get
    let ints := c.vars.filter fun w => w.ty == .int && readable c w && w.name != v.name
    match ← choose? ints with
    | some w => do markBusy w.name; pure (.place (.var w.name))
    | none => pure (.int 1)

/-- The lists and views of elements of the type `u` in scope. -/
def rowsOf (c : Ctx) (u : Ty) : List Var := c.vars.filter fun v => rowTy? v.ty == some u && readable c v

/-- What the views of the list or view `v` refer into: what a view does itself,
or `v` when it is a list or a parameter. -/
def shownRoots (v : Var) : List Name := if isView v.ty && !v.roots.isEmpty then v.roots else v.name :: v.roots

/-- A value of the type `t` out of a slice: an element, the length, a new
list of its elements, or a comparison with a list. -/
def viewValue (env : Env) (t : Ty) : GC (Option Expr) := do
  let c ← get
  let u := (rowTy? t).getD (← lift (pick (.int :: env.scalars ++ env.elems) .int))
  let counted := (t == .int || t == .bool) && (← lift (chance 1 2))
  let some v ← choose? ((rowsOf c (if isList t || counted then u else t)).filter fun v => !isList t || isList v.ty) | pure none
  for x in v.name :: v.roots do markBusy x
  let (e, n) ← sliceOf v
  match t with
  | .list u =>
    if env.copying t == .none then return none
    if ← lift (chance 1 2) then return some (.listInit u [e])
    let step ← lift (pick [1, 2, -1, -2] 1)
    let bound (k : Nat) : GC (Option Expr) := do
      pure (if ← lift (chance 1 2) then none else some (.int (k : Nat)))
    pure (some (slice (.var v.name) (← bound 0) (← bound v.minLen) (some (.int step))))
  | _ =>
    if counted && t == .int then return some (.call "len" [e])
    if counted then
      if !isScalar u then return none
      let some w ← choose? ((rowsOf c u).filter fun w => !c.chosen || isView w.ty) | return none
      for x in w.name :: w.roots do markBusy x
      return some (.binary (← lift (pick [.eq, .ne] .eq)) e (.place (.var w.name)))
    if n == 0 || env.copying t != .implicit then return none
    pure (some (.place (.index (valuePlace e) (.int (← lift (below n))))))

/-- An argument for a parameter of the view type `t`: a list or a view of the
statement's to pass, a slice of one, or a literal, whose elements `made`
gives. -/
def viewArg (t : Ty) (made : Ty → GC Expr) : GC (Option Expr) := do
  let some u := rowTy? t | pure none
  let c ← get
  let changing := t == viewTy u .changing
  if !changing && (← lift (chance 1 5)) then
    let es ← (List.range (← lift (between 1 3))).mapM fun _ => made u
    return some (.list .unknown es)
  let some v ← choose? ((rowsOf c u).filter fun v => passable c v && (!changing || alterable c v)) | pure none
  let e ← if ← lift (chance 1 2) then Prod.fst <$> sliceOf v else pure (.place (.var v.name))
  markPassed v
  pure (some e)

/-- A statement about a view: one that declares it, gives it another value,
changes its elements, prints them, or adds them to another list. -/
def viewStmt (env : Env) (value : Ty → GC Expr) : GC (Option (List Stmt)) := do
  let c ← get
  let rows := c.vars.filter fun v => (rowTy? v.ty).isSome && readable c v
  let declared : GC (Option (List Stmt)) := do
    let some v ← choose? rows | pure none
    let u := (rowTy? v.ty).getD .int
    for x in v.name :: v.roots do markBusy x
    let whole ← if isList v.ty then lift (chance 1 6) else pure false
    let (e, n) ← if whole then pure (.place (.var v.name), v.minLen) else sliceOf v
    let w ← lift (fresh "w")
    declare { name := w, ty := viewTy u, mutable := v.mutable, depth := c.depth, minLen := n, roots := shownRoots v }
    pure (some [.decl w (if whole || (← lift (chance 1 3)) then viewTy u else .unknown) (some e)])
  let assigned : GC (Option (List Stmt)) := do
    let some w ← choose? (c.vars.filter fun w => isView w.ty && !w.pinned && !w.frozen && w.depth == c.depth &&
      !w.roots.isEmpty) | pure none
    let some v ← choose? (rows.filter fun v => shownRoots v == w.roots && v.mutable == w.mutable) | pure none
    for x in v.name :: v.roots do markBusy x
    let (e, n) ← sliceOf v
    modifyVar w.name fun w => { w with init := true, minLen := n, reset := true }
    pure (some [.assign (.var w.name) e])
  let changed : GC (Option (List Stmt)) := do
    let some w ← choose? (rows.filter fun w => isView w.ty && alterable c w && passable c w) | pure none
    let u := (rowTy? w.ty).getD .int
    if u.isNum && (← lift (chance 1 2)) then return some [.expr (.method (.var w.name) "reverse" [])]
    if env.copying u == .none then return none
    markPassed w
    pure (some [.expr (.method (.var w.name) "fill" [← value u])])
  let printed : GC (Option (List Stmt)) := do
    let some v ← choose? (rows.filter fun v => (rowTy? v.ty).any isScalar && passable c v) | pure none
    let (e, _) ← sliceOf v
    markPassed v
    pure (some [.print [e]])
  let extended : GC (Option (List Stmt)) := do
    let some xs ← choose? (c.vars.filter fun v => isList v.ty && v.mutable && !v.frozen && readable c v &&
      lockable c v && changeable c v && env.copying v.ty != .none) | pure none
    let u := (rowTy? xs.ty).getD .int
    -- In a loop, a slice of another list could double it at each step.
    let others := rows.filter fun v => xs.depth == c.depth && rowTy? v.ty == some u && !(v.name :: v.roots).contains xs.name
    let (e, n) ← match ← choose? others with
      | some v => sliceOf v
      | none => do
        markLocked xs.name
        let es ← (List.range (← lift (between 1 2))).mapM fun _ => value u
        pure (.list .unknown es, es.length)
    endViews xs.name
    modifyVar xs.name fun w => { w with minLen := w.minLen + n }
    pure (some [.expr (.method (.var xs.name) "extend" [e])])
  let g ← lift (weighted [(6, pure declared), (3, pure assigned), (6, pure changed), (1, pure printed),
    (12, pure extended)] (pure declared))
  g

/-- `len(xs) > k` for a list or a view that may be shorter, with its name and
the length that it has where the test holds. -/
def lengthTest : GC (Option (Expr × Name × Nat)) := do
  let c ← get
  let some v ← choose? (c.vars.filter fun v => (rowTy? v.ty).isSome && readable c v && v.minLen < 2) | pure none
  let k ← lift (between v.minLen 2)
  pure (some (.binary .gt (.call "len" [.place (.var v.name)]) (.int k), v.name, k + 1))

end MojoGrimoireGen.Full
