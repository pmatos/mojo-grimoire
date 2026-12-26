import MojoGrimoire.Parse.Gathered
import MojoGrimoire.Parse.Hoist
import MojoGrimoire.Parse.TemplateHoles
import MojoGrimoire.Parse.ValueTransfer

/-!
What changing a part of a subscript read late does (#1599).

`s[i]`, where `s` is a struct with a getter and a setter, is no place: the
getter gives a value, and the setter takes one. So a change of a part of it,
`s[i].f = v`, changes a copy of the whole, which is then stored back:
`t = s[i]`, `t.f = v`, `s[i] = t`. When what holds the part is itself such a
part, as in `s[i].g.f = v`, storing it back is a change of that kind again.

A part that a call changes, as an argument for a `mut` parameter or as the
receiver of a method that changes it, is copied into a temporary, which the
call changes, and is then stored back in the same way. The compiler reads the
operands of the call that it does not change first, then the parts, from left
to right, and stores the parts back from right to left. An augmented
assignment is such a change, of a copy of the part, by the value on its right.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- For each index of the place `p`, whether the getter takes it into a `var`
parameter, so that a value made for the index is gone after the first call, or
the setter takes it `mut`, to which no such value may be passed. -/
def TyEnv.takesIndex (prog : Program) (env : TyEnv) (p : Place) : List Bool :=
  let indexParams (m : Name) := ((declaredMethod prog (env.placeTy prog p) m).map (·.2.params.tail)).getD []
  let changed := (indexParams "__setitem__").map (·.conv == .mutable)
  (indexParams "__getitem__").zipIdx.map fun (prm, i) =>
    prm.conv == .owned && !registerValue prog prm.ty || changed.getD i false

mutual
/-- The place `p` with each hidden variable that holds one of its indices
read, and not moved out, since the setter reads the index again. One that a
`var` parameter takes is moved, and so cannot be read again. -/
def TyEnv.readAgain (prog : Program) (env : TyEnv) : Place → Place
  | .field p f => .field (env.readAgain prog p) f
  | .index p i => .index (env.readAgain prog p) (env.indexAgain prog (env.takesIndex prog p) i)
  | .transferred p => if isCondValue (.transferred p) then p else .transferred (env.readAgain prog p)
  | p => p

/-- The index `i`, or each of several, as `readAgain` gives it, where `taken`
says which the getter takes (`takesIndex`). -/
def TyEnv.indexAgain (prog : Program) (env : TyEnv) (taken : List Bool) : Expr → Expr
  | .call f es => if isBoundIndices f then .call f (env.indicesAgain prog taken es) else .call f es
  | .place p => if taken.headD false then .place p else .place (env.readAgain prog p)
  | .transfer p => if isCondValue (.transferred p) && !taken.headD false then .place p else .transfer p
  | e => e

/-- Each of the indices `es` as `indexAgain` gives it. -/
def TyEnv.indicesAgain (prog : Program) (env : TyEnv) (taken : List Bool) : List Expr → List Expr
  | [] => []
  | e :: es => env.indexAgain prog (taken.take 1) e :: env.indicesAgain prog (taken.drop 1) es
end

/-- Whether the operand `e` is a whole subscript read late, whose getter gives
the value. -/
def TyEnv.wholeLate (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  match e with
  | .place p => !env.lateField prog p && match (inferExpr prog env .unknown e).1 with
      | .call f _ => lateGetter prog f
      | _ => false
  | _ => false

/-- Whether the operand `e` is converted to a struct of the type `t` where that
is expected. -/
def TyEnv.converts (prog : Program) (env : TyEnv) (t : Ty) (e : Expr) : Bool :=
  t matches .struct _ && (inferExpr prog env .unknown e).2.any (· != t)

/-- The value `e` in a hidden variable of the type `t`. -/
def BodyScope.valueNow (sc : BodyScope) (t : Ty) (e : Expr) : LowerM Expr := do
  if (← get).env.refResult sc.prog (inferExpr sc.prog (← get).env .unknown e).1 then return ← sc.save e
  let h ← hiddenName
  sc.emit (.decl h t (some e))
  sc.heldValue h

/-- The operand `e` of the type `t`, in a hidden variable if it is a whole subscript read late. -/
def BodyScope.lateNow (sc : BodyScope) (t : Ty) (e : Expr) : LowerM Expr := do
  if (← get).env.wholeLate sc.prog e then sc.valueNow t e else pure e

/-- The type that a value assigned to the place `p` takes first: that of `p`,
or of what its getter gives. -/
def TyEnv.takenTy (prog : Program) (env : TyEnv) (p : Place) : Ty :=
  ((inferPlace prog env p).ty <|> env.placeTy prog p).getD .unknown

/-- The elements `es` of a literal of which a type is expected, read. A whole
subscript read late is a value there, made in the turn of its element. A field
of one is a place, whose getter is called once all the values are made
(`loadTuple`). -/
def BodyScope.elementsRead (sc : BodyScope) (es : List Expr) : LowerM (List Expr) := do
  let es ← es.mapM fun e => do
    sc.lateNow .unknown (← sc.hoist e)
  sc.loadTuple es

/-- The value `e`, of which the type `t` is expected, evaluated before the
place that takes it is read, but for a place other than a whole subscript read
late, and a constant, which are read when they are stored if nothing converts
them. -/
def BodyScope.storedValue (sc : BodyScope) (t : Ty) (e : Expr) : LowerM Expr := do
  match e with
  | .place p =>
    let e := .place (← sc.hoistPlace p)
    let env := (← get).env
    if env.wholeLate sc.prog e || env.converts sc.prog t e then sc.valueNow t e else pure e
  | .transfer p => do pure (.transfer (← sc.hoistPlace p))
  | .list .. => do sc.valueNow t (← sc.loadLiteral e)
  | e => if constantArg e && !(← get).env.converts sc.prog t e then pure e else sc.valueNow t e

/-- The operand `e` that a call does not change, once its getter is called and
once it is copied into the parameter `prm` or converted to its type, before the parts that the call
changes are read. -/
def BodyScope.readFirst (sc : BodyScope) (prm : Option Param) (e : Expr) : LowerM Expr := do
  let env := (← get).env
  let owned := prm.any (·.conv == .owned)
  let t := (prm.map (·.ty)).getD .unknown
  match e with
  | .place p =>
    if owned || env.wholeLate sc.prog e || env.converts sc.prog t e then sc.valueNow t e
    else if env.lateField sc.prog p then
      let h ← hiddenName
      sc.emit (.refDecl h e)
      pure (.place (.var h))
    else pure e
  | .list .. => do if constantArg e then pure e else sc.valueNow t (← sc.loadLiteral e)
  | e => if env.converts sc.prog t e then sc.valueNow t e else pure e

/-- The index `i`, or each of several, as `readFirst` gives it. -/
def BodyScope.readIndexFirst (sc : BodyScope) : Expr → LowerM Expr
  | .call "$attribute" es => pure (.call attributeCall es)
  | .call f es => do if isBoundIndices f then pure (.call f (← es.mapM (sc.readFirst none))) else sc.readFirst none (.call f es)
  | i => sc.readFirst none i

/-- Stores the value `v` into the place `p`, whose indices are evaluated: into
a copy of what holds it, which is stored in turn, when `p` is a part of a
subscript read late. A getter in an index is called before that of what holds
`p`. -/
def BodyScope.storePart (sc : BodyScope) : Place → Expr → LowerM Unit
  | .field p f, v => do
    if (← get).env.storedBack sc.prog p then
      let h ← hiddenName
      sc.emit (.decl h .unknown (some (.place p)))
      sc.emit (.assign (.field (.var h) f) v)
      sc.storePart p (← sc.heldValue h)
    else sc.emit (.assign (.field p f) v)
  | .index p i, v => do
    if (← get).env.partOfLate sc.prog (.index p i) then
      let i ← sc.readIndexFirst i
      let h ← hiddenName
      sc.emit (.decl h .unknown (some (.place p)))
      sc.emit (.assign (.index (.var h) i) v)
      sc.storePart p (← sc.heldValue h)
    else sc.emit (.assign (.index p i) v)
  | p, v => sc.emit (.assign p v)

/-- Assigns the value `e` to the place `p`, a part of a subscript read late. A
setter of the part itself takes its index, which it alone reads, and a part `e`
of another such subscript as operands, whose getters come first. -/
def BodyScope.assignPart (sc : BodyScope) (p : Place) (e : Expr) : LowerM Unit := do
  let t := (← get).env.takenTy sc.prog p
  let p ← sc.hoistPlace p
  let again := (← get).env.readAgain sc.prog
  let p : Place := match p with
    | .index q i => .index (again q) i
    | p => again p
  let e ← sc.storedValue t e
  let env := (← get).env
  let late := match e with | .place q => env.lateField sc.prog q | _ => false
  match p, late with
  | .index q i, true => do
    let i ← sc.readIndexFirst i
    sc.storePart (.index q i) (← sc.readFirst none e)
  | p, _ => sc.storePart p e

/-- Does the augmented assignment `f` of `e` to the place `p`, a part of a
subscript read late. -/
def BodyScope.augmentPart (sc : BodyScope) (f : Name) (p : Place) (e : Expr) : LowerM Unit := do
  let p ← sc.hoistPlace p
  let p := (← get).env.readAgain sc.prog p
  let e ← sc.readFirst none (← sc.hoist e)
  if !(← get).env.partOfLate sc.prog p then return ← sc.emit (.expr (.call f [.place p, e]))
  let h ← hiddenName
  sc.emit (.decl h .unknown (some (.place p)))
  sc.emit (.expr (.call f [.place (.var h), e]))
  sc.storePart p (← sc.heldValue h)

/-- The parameters of the method `m` of the String `p` when it writes to it, and so changes
its receiver. -/
def TyEnv.textWriter (prog : Program) (env : TyEnv) (p : Place) (m : Name) : Option (List Param) := do
  guard (env.placeTy prog p == some .string && (m == "write" || m == "write_string"))
  return [⟨.mutable, "self", .string⟩]

/-- The assignment to an element that nothing can assign to
(`TyEnv.elementOfLate`), which is rejected. -/
def fixedElement : Stmt := .decl "_" (indexErrorType (.immutablePlace (.var "_"))) none

/-- What rejects a change of a part of the subscript `p` of a value, of type `t`
(`TyEnv.copiedOfValue?`): the copy, where the type has no implicit one, and then the store. -/
def fixedCopy (p : Place) (t : Ty) : List Stmt := [.decl "$copied" t (some (.place p)), fixedElement]

/-- The operands of the call `e`, with the receiver of a method first, and the
parameters that take them. -/
def TyEnv.operands (prog : Program) (env : TyEnv) (e : Expr) : List Expr × List Param :=
  let prms := match (inferExpr prog env .unknown e).1 with
    | .call f _ => ((callSig prog f).toOption.map (·.params)).getD []
    | .method p m es => ((env.placeTy prog p <|> some (env.takenTy prog p)).bind fun t => (methodSig prog t m es.length).toOption.map
        (·.allParams)).getD []
    | _ => []
  match e with
  | .method p m es => (.place p :: es, (env.textWriter prog p m).getD prms)
  | .call _ es => (es, prms)
  | _ => ([], [])

/-- What rejects the call `e` when it changes a part of a subscript of a value (`fixedCopy`). -/
def TyEnv.changedCopy (prog : Program) (env : TyEnv) (e : Expr) : List Stmt :=
  let copied (e : Expr) := match e with | .place p => env.copiedOfValue? prog p | _ => none
  let held := match e with | .method p _ es => Expr.place p :: es | .call _ es => es | _ => []
  if !held.any (copied · |>.isSome) then [] else
  let (es, prms) := env.operands prog e
  match (es.zip prms).findSome? fun (e, prm) => if prm.conv == .mutable then copied e else none with
  | some (q, t) => fixedCopy q t
  | none => []

/-- Whether the call that takes the operand `e` with the parameter `prm`
changes a part of a subscript read late. -/
def TyEnv.changesPart (prog : Program) (env : TyEnv) (prm : Param) : Expr → Bool
  | .place p => prm.conv == .mutable && env.partOfLate prog p
  | _ => false

/-- Whether the place `p` is a whole subscript read late of a value of the library's
own types, such as a list, whose methods change it in place. -/
def TyEnv.libraryPart (prog : Program) (env : TyEnv) (p : Place) : Bool :=
  p matches .index .. && env.storedBack prog p && !(env.takenTy prog p matches .struct _ | .unknown)

/-- Whether the call `e` changes a part of a subscript read late, or is a method that
changes a whole one that is a value of the library. -/
def TyEnv.writesPart (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  readsLate prog &&
    let part (e : Expr) : Bool := match e with | .place p => env.partOfLate prog p | _ => false
    let whole := match e with | .method p .. => env.libraryPart prog p | _ => false
    (match e with | .method p _ es => whole || env.partOfLate prog p || es.any part | .call _ es => es.any part | _ => false) &&
    let (es, prms) := env.operands prog e
    whole && prms.head?.any (·.conv == .mutable) || (es.zip prms).any fun (e, prm) => env.changesPart prog prm e

/-- Whether the call `e` changes a part of a subscript, which a setter stores back (`TyEnv.writesPart`) or
which nothing can store (`TyEnv.changedCopy`). -/
def TyEnv.changesSubscript (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  env.writesPart prog e || !(env.changedCopy prog e).isEmpty

/-- Whether the call `e` changes a part that a setter stores back (`TyEnv.writesPart`), once
what rejects a change of a copy that nothing can store is emitted (`TyEnv.changedCopy`). -/
def BodyScope.storesBack (sc : BodyScope) (e : Expr) : LowerM Bool := do
  let env := (← get).env
  (env.changedCopy sc.prog e).forM sc.emit
  pure (env.writesPart sc.prog e)

/-- The call `e`, whose operands are evaluated, of which it changes a part of a
subscript read late: the value that it gives, once each part is stored back. -/
def BodyScope.callChanging (sc : BodyScope) (e : Expr) : LowerM Expr := do
  let (es, prms) := (← get).env.operands sc.prog e
  let changes (env : TyEnv) (prm : Option Param) (e : Expr) : Bool :=
    prm.any fun prm => prm.conv == .mutable && match e with
      | .place p => env.partOfLate sc.prog p || env.storedBack sc.prog p
      | _ => false
  let es ← es.zipIdx.mapM fun (e, i) => do
    if changes (← get).env prms[i]? e then pure e else sc.readFirst prms[i]? e
  let mut args : List Expr := []
  let mut stores : List (Place × Name) := []
  for (e, i) in es.zipIdx do
    let env := (← get).env
    match e with
    | .place p =>
      if changes env prms[i]? e then
        let p := env.readAgain sc.prog p
        let h ← hiddenName
        sc.emit (.decl h .unknown (some (.place p)))
        stores := (p, h) :: stores
        args := args ++ [.place (.var h)]
      else if prms[i]?.any fun prm => registerValue sc.prog prm.ty && prm.conv != .mutable && prm.conv != .ref then
        args := args ++ [← sc.valueNow ((prms[i]?.map (·.ty)).getD .unknown) e]
      else args := args ++ [e]
    | e => args := args ++ [e]
  let r ← sc.save (match e, args with
    | .method _ m _, .place p :: args => .method p m args
    | .call f _, args => .call f args
    | e, _ => e)
  for (p, h) in stores do sc.storePart p (← sc.heldValue h)
  pure r

mutual
/-- Whether evaluating the place `p` makes the value of a conditional. -/
def Place.splits (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ => false
  | .field p _ | .transferred p => Place.splits prog env p
  | .index p i => Place.splits prog env p || Expr.splits prog env i || env.indexFirst prog p i || env.indicesWait prog p i
  | .deref _ e => Expr.splits prog env e

/-- Whether evaluating the expression `e` makes the value of a conditional,
one that is no reference to two places, or runs a call whose conversions
wait for its arguments (`TyEnv.waits`). -/
def Expr.splits (prog : Program) (env : TyEnv) : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false
  | .place p | .copy p => Place.splits prog env p
  | .transfer p => !env.placeless prog p && Place.splits prog env p
  | .call "$if" [c, a, b] => (env.picked prog a b).isNone || Expr.splits prog env c
  | .call "$chain" _ | .call "$assign" _ | .call "$comp" _ | .call "$static" _ | .call "$turned" _ => true
  | .call "List" [e] => env.gathers prog .unknown e || Expr.splits prog env e || env.waits prog (.call "List" [e]) ||
      env.writesPart prog (.call "List" [e]) || env.pointsToValue prog (.call "List" [e])
  | .call f es => Expr.listSplits prog env es || env.waits prog (.call f es) || env.changesSubscript prog (.call f es) ||
      env.pointsToValue prog (.call f es) || !(env.madeHoles prog (.call f es)).isEmpty ||
      f == tupleCall && seesTurns prog && env.elementsTurn prog es true
  | .list _ es => Expr.listSplits prog env es || env.gettersWait prog es || env.mixedElems prog es ||
      seesTurns prog && env.elementsTurn prog es true
  | .listInit t es => es.any (env.gathers prog t) || Expr.listSplits prog env es || env.gettersWait prog es || env.mixedElems prog es
  | .method p m es => Place.splits prog env p || Expr.listSplits prog env es || env.waits prog (.method p m es) ||
      env.changesSubscript prog (.method p m es) || env.pointsToValue prog (.method p m es) ||
      env.findsForStatic prog p m es
  | .callValue _ c es => Expr.splits prog env c || Expr.listSplits prog env es
  | .unary _ a | .temp _ a | .withDrops a .. => Expr.splits prog env a
  | .binary op a b => Expr.splits prog env a || Expr.splits prog env b || env.waits prog (.binary op a b) ||
      op != .and && op != .or && env.gettersWait prog [a, b]

/-- Whether one of the expressions `es` makes the value of a conditional. -/
def Expr.listSplits (prog : Program) (env : TyEnv) : List Expr → Bool
  | [] => false
  | e :: es => Expr.splits prog env e || Expr.listSplits prog env es
end

end MojoGrimoire.Parse
