import MojoGrimoireGen.Full.Value
import MojoGrimoire.Parse.Unpacking

/-!
The statements of the generator over the whole subset that give a variable
or a part of one a value (#501): declarations, assignments, operators in
place, `append`, patterns that take a tuple apart, and folds of a value into
the checksum.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoireGen

/-- The shape of a function body: the most levels an expression nests, the
most statements a block holds, and the most blocks a statement nests. -/
structure Shape where
  exprDepth : Nat := 2
  blockLength : Nat := 4
  nesting : Nat := 2
  /-- Whether the checksum's values are printed as they are folded in. -/
  verbose : Bool := false
  deriving Repr

/-- The types a variable may have: `Int`, `Bool`, and, as the features
allow, the program's other number types, `String`, the structs, the tuple
types, the types of optional values, `List[Int]`, lists of another number type and of strings, lists of structs and tuples, and the types of the dictionaries. -/
def varTypes (env : Env) : List Ty :=
  let numbers := env.features.numbers.map .num
  [.int, .int, .bool] ++ numbers ++ (if env.features.structs then (env.structs.filter (!·.archetype)).map (.struct ·.name) else []) ++
    env.tuples ++ env.optionals ++ env.dicts ++
    (if env.features.strings then [Ty.string, .string] else []) ++
    (if env.features.lists then [.list .int] ++
      (numbers.take 1 ++ (if env.features.strings then [Ty.string] else []) ++ env.elems).map .list else [])

/-- Declares a fresh variable of type `t`, which holds a value or not, in
the innermost loop. -/
def declareFresh (pfx : String) (t : Ty) (init : Bool) (minLen : Nat := 0) : GC Name := do
  let x ← lift (fresh pfx)
  declare { name := x, ty := t, init, depth := (← get).depth, minLen }
  pure x

/-- A `print` of a part of the variable `v`: a number or a `Bool`, or else a
tuple of these, or the length of a list, or whether an `Optional` is empty. -/
def printPart (env : Env) (v : Var) : List Stmt :=
  if (rowTy? v.ty).isSome || (pairTys? v.ty).isSome then [.print [.call "len" [.place (.var v.name)]]] else
  match (paths env v).find? (isScalar ·.2) <|> (paths env v).find? (printable ·.2) with
  | some (p, _) => [.print [.place p]]
  | none => if (heldTy? v.ty).isSome then [.print [isNone (.var v.name)]] else []

/-- The function that `e` calls, if its value has parts or is a string. -/
def wholeCall? (env : Env) (e : Expr) : Option FInfo :=
  let find (f : Name) := env.funs.find? fun fi => fi.name == f && (showsEnd fi.result || fi.result == .string)
  match e with
  | .call "$if" [_, a, b] => match wholeCall? env a, wholeCall? env b with
    | some f, some g => some (if f.raises then f else g)
    | f?, g? => f? <|> g?
  | .call f _ | .callValue _ (.place (.index (.var f) _)) _ => find f
  | _ => none

/-- What follows a statement that gives the variable `x` the value of `e`:
a `print` of a part of `x` when `e` is a call of a function. When such a
value is never read, the model destroys it after the temporaries of the
call (`u_call_temp` in `tests/sweep/destruction/`), and gets stuck when the
call raises (`a_unread_result` in `tests/sweep/raising/`), as `o[]` does
(`optionalStmt`). It also destroys too late the unread value of a comprehension
(`ur_*` in `tests/sweep/comprehensions/`). -/
def readResult (env : Env) (x : Name) (e : Expr) : GC (List Stmt) := do
  let some v := (← get).var? x | pure []
  let comprehension := showsEnd v.ty && e matches .call "$comp" _
  pure (if comprehension || (wholeCall? env e).isSome then printPart env v else [])

/-- `var x: T = e`, or `var x = e`, which inference types; a list is
declared with a literal of a few elements, whose number it then has. -/
def declStmt (env : Env) (sh : Shape) : GC (List Stmt) := do
  let t ← lift (pick (varTypes env) .int)
  match t with
  | .list u => do
    if ← lift (chance 2 3) then
      let n ← lift (below 4)
      let es ← (List.range n).mapM fun _ =>
        if u == .string then textArg env sh.exprDepth
        else if (heldTy? u).isSome then return (← optionalFor env u sh.exprDepth).1
        else genE env u sh.exprDepth
      let x ← declareFresh "xs" t true n
      pure [.decl x t (some (.list .unknown es))]
    else
      let e ← genE env t sh.exprDepth
      let x ← declareFresh "xs" t true
      pure (.decl x t (some e) :: (← readResult env x e))
  | _ => do
    if t == .string && (← lift (chance 1 4)) then
      let annot ← if ← lift (chance 1 2) then pure t else pure .unknown
      return [.decl (← declareFresh "v" t true) annot (some (← lift textLit))]
    -- The type of a number is written where a bare literal takes it.
    if let .num n := t then
      if t != .int && (← lift (chance 1 4)) then
        let e ← lift (numberLit n)
        return [.decl (← declareFresh "v" t true) t (some e)]
    if let some ts := elemTys? t then
      if ts.all isScalar && (← lift (chance 1 4)) then
        let es ← ts.mapM fun et => match et with
          | .num n => lift (numberLit n)
          | .string => lift textLit
          | _ => do pure (.bool (← lift (chance 1 2)))
        return [.decl (← declareFresh "v" t true) t (some (tupleLit es))]
    if (heldTy? t).isSome && (← lift (chance 3 4)) then
      let (e, held) ← optionalFor env t sh.exprDepth
      let x ← declareFresh "v" t true (if held then 1 else 0)
      return .decl x t (some e) :: (← readResult env x e)
    let e := filling env t (← genE env t sh.exprDepth)
    let annot ← if ← lift (chance 2 3) then pure t else pure .unknown
    let x ← declareFresh "v" t true
    pure (.decl x annot (some e) :: (← readResult env x e))

/-- `var v = e` for a value `e` out of an optional place (`heldOf`), or
`_ = o.take()`, also after the declaration of `o`, or `o = None`. -/
def optionalStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let some t ← choose? env.optionals | pure none
  let u := (heldTy? t).getD .int
  if ← lift (chance 1 4) then
    let c ← get
    let some v ← choose? (c.vars.filter fun v => v.ty == t && replaceable v && unviewed c v && lockable c v && emptiable c v)
      | return none
    modifyVar v.name fun w => { w with init := true, minLen := 0, reset := true }
    return some [.assign (.var v.name) noneLit]
  if ← lift (chance 1 4) then
    if let some e ← takeOf u then return some [.discard e]
    let e ← genE env u sh.exprDepth
    let x ← declareFresh "v" t true
    let y ← declareFresh "v" u true
    modifyVar x fun w => { w with reset := true }
    return some [.decl x t (some e), .decl y .unknown (some (.method (.var x) "take" []))]
  let some e ← heldOf env u (sh.exprDepth - 1) | pure none
  let y ← declareFresh "v" u true
  let c ← get
  let read := match e with
    | .method _ "__getitem__" _ => (c.var? y).map (printPart env ·)
    | _ => none
  pure (some (.decl y (if ← lift (chance 1 2) then u else .unknown) (some e) :: read.getD []))

/-- A value of the type `t` for the variable `v` or a part of it. A string
from outside the loop is given no text that another string goes into, or a
bare literal. An `Optional` takes a conditional expression that has no type of
its own only where `typed` holds. -/
def valueFor (env : Env) (sh : Shape) (v : Var) (t : Ty) (typed : Bool := true) : GC Expr := do
  if (heldTy? t).isSome then return (← optionalFor env t sh.exprDepth typed).1
  if t != .string then return ← genE env t sh.exprDepth
  if ← lift (chance 1 4) then return ← lift textLit
  if !outside (← get) v then return ← genE env t sh.exprDepth
  let u ← lift (pick ([Ty.int] ++ env.scalars.filter (· != .string)) .int)
  pure (toText (← leaf env u 1))

/-- `x = e` for a variable of type `t` that may be replaced whole: locked
first, with the list that it refers into, so that `e` does not read it. -/
def assignVar (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  let targets := c.vars.filter fun v => replaceable v && unviewed c v && lockable c v &&
    (!isList v.ty || v.depth == c.depth && changeable c v)
  let some v ← choose? targets | pure none
  markPassed v
  endViews v.name
  let (e, held) ← match heldTy? v.ty with
    | some u => if emptiable c v then optionalFor env v.ty sh.exprDepth else do
        pure (← genE env u sh.exprDepth, true)
    | none => do pure (filling env v.ty (← valueFor env sh v v.ty), false)
  modifyVar v.name fun w => { w with init := true, minLen := if held then 1 else 0, reset := true }
  pure (some (.assign (.var v.name) e :: (← readResult env v.name e)))

/-- Whether the compiler may crash on an assignment to the place `p` of type
`t`: a tuple in a field of a field, when the outer field is assigned later
(`docs/conformance/compiler-bugs/issue-1592-nested-tuple.json`). -/
def crashes (p : Place) (t : Ty) : Bool := match p with
  | .field (.field ..) _ => (elemTys? t).isSome
  | _ => false

/-- `p.f = e`, `p.f.g = e` or `xs[k] = e` for a place whose root may
change, locked first. No part that has parts itself is replaced where the
variable is `kept`, or in a function that takes values in brackets
(`par_part_uncalled` in `tests/sweep/comptime-params/`), no part on which the compiler may crash, and none is given the
value of a call that may raise, as for `readResult`. -/
def assignPart (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  let fields := c.vars.flatMap fun v =>
    if alterable c v && !gone c v && readable c v && lockable c v then
      ((paths env v).drop 1).filterMap fun (p, t) =>
        if (v.kept || c.valued) && hasParts t || crashes p t then none else some (p, t, v)
    else []
  let elements := c.vars.filterMap fun v => match rowTy? v.ty with
    | some u => if alterable c v && !gone c v && readable c v && lockable c v && v.minLen > 0 &&
        !((v.kept || c.valued) && hasParts u) then
        some (Place.index (.var v.name) (.int 0), u, v) else none
    | _ => none
  let some (p, t, v) ← choose? (fields ++ elements) | pure none
  let p ← match p with
    | .index b@(.var _) _ => do
      if (rowTy? v.ty).isSome then pure (Place.index b (.int (← lift (below v.minLen)))) else pure p
    | p => pure p
  markLocked v.name
  -- A `join` of the list whose element a view shows would be rejected.
  for x in v.roots do if t == .string then markLocked x else markBusy x
  if !isList v.ty || p matches .field .. then modifyVar v.name fun w => { w with stored := true }
  let e ← valueFor env sh v t
  pure (if (wholeCall? env e).any (·.raises) then none else some [.assign p e])

/-- `p += e` for a number or a string in a place whose root may change, or
`-=` or `*=` for a number. -/
def inPlaceStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  let places := (env.scalars.filter (· != .bool)).eraseDups.flatMap fun t =>
    ((mutablePlaces env c t).filter fun (_, v) => !gone c v).map fun (p, v) => (p, v, t)
  let some (p, v, t) ← choose? places | pure none
  markPassed v
  if p matches .field .. | .index .. then modifyVar v.name fun w => { w with stored := true }
  let op ← if t == .string then pure "+=" else lift (pick ["+=", "-=", "*="] "+=")
  let e ← match t with
    | .num n => if t != .int && (← lift (chance 1 3)) then lift (numberLit n) else genE env t sh.exprDepth
    | t => valueFor env sh v t
  pure (some [.expr (.call op [.place p, e])])

/-- `xs.append(e)`, after which `xs` has one more element. -/
def appendStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  let some v ← choose? (c.vars.filter fun v => isList v.ty && v.mutable && !v.frozen &&
    readable c v && lockable c v && changeable c v) | pure none
  let .list u := v.ty | pure none
  markLocked v.name
  let e ← valueFor env sh v u (typed := false)
  endViews v.name
  modifyVar v.name fun w => { w with minLen := w.minLen + 1 }
  pure (some [.expr (.method (.var v.name) "append" [e])])

/-- Folds a number, a `Bool` or a string in a place that the statement may read into the
checksum (`MojoGrimoireGen.Checksum`). -/
def foldStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let c ← get
  let places := env.scalars.flatMap fun t =>
    (readablePlaces env c t).map fun (p, v) => (p, v, t)
  let some (p, v, t) ← choose? places | pure none
  markBusy v.name
  pure (some (fold sh.verbose (.place p) t))

/-- `a, b = b, a` for two variables of one type that is copied implicitly
and that the statement may both replace. -/
def swapStmt (env : Env) : GC (Option (List Stmt)) := do
  let c ← get
  let vs := c.vars.filter fun v => readable c v && lockable c v && replaceable v && unviewed c v &&
    env.copying v.ty == .implicit && (heldTy? v.ty).isNone
  let some v ← choose? vs | pure none
  let some w ← choose? (vs.filter fun w => w.ty == v.ty && w.name != v.name) | pure none
  let (a, b) := (Expr.place (.var v.name), Expr.place (.var w.name))
  pure (some (unpackStmts .assign [a, b] .unknown (tupleLit [b, a])))

/-- `var a, b = e` for a tuple type that the program uses, or `a, b = e` for
variables that the statement may replace, locked first, so that `e` does
not read them. When `e` is a place, its elements are copied, so each must
be copied implicitly. A literal that a pattern takes apart may hold places
alone. A `var` pattern may name an element `_`. -/
def unpackStmt (env : Env) (sh : Shape) : GC (Option (List Stmt)) := do
  let some t ← choose? env.tuples | pure none
  let ts := (elemTys? t).getD []
  let value : GC Expr := do
    if ← lift (chance 1 4) then
      if let some e ← implicitOf env t then return e
    if ← lift (chance 1 3) then
      return tupleLit (← ts.mapM fun et => genE env et (sh.exprDepth - 1))
    -- A borrowed copy or transfer aside, any value of the type.
    match ← genE env t sh.exprDepth with
    | .place p => if env.copying t == .implicit then pure (.place p) else pure (.copy p)
    | e => pure e
  if ← lift (chance 1 3) then
    let mut names : List Name := []
    for et in ts do
      let c ← get
      let some v ← choose? (c.vars.filter fun v => v.ty == et && replaceable v && unviewed c v && lockable c v && emptiable c v) | return none
      markLocked v.name
      names := names ++ [v.name]
    let e ← value
    for x in names do modifyVar x fun w => { w with init := true, minLen := 0, reset := true }
    pure (some (unpackStmts .assign (names.map (.place ∘ .var)) .unknown e))
  else
    let e ← value
    -- The model gets stuck when a call raises and no part of its result is read.
    let read := (wholeCall? env e).any (·.raises)
    let names ← ts.mapM fun et => do
      if !read && (← lift (chance 1 8)) then pure "_" else declareFresh "v" et true
    let c ← get
    let reads := if read then (names.filterMap c.var?).flatMap (printPart env) else []
    pure (some (unpackStmts .var (names.map (.place ∘ .var)) .unknown e ++ reads))

end MojoGrimoireGen.Full
