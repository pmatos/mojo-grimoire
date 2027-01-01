import MojoGrimoire.Parse.Lowering
import MojoGrimoire.Parse.PointerTemps

/-!
The operands of an operation evaluated before it, in hidden variables.

A statement whose value needs statements of its own, such as a conditional
expression (#1753), first evaluates what stands on the left of it: the calls
and the indices of the operands there, each in a hidden variable (`hoist`).
The places are read once the operation runs, as they always are.

The arguments of a call that converts one of them, or that reads a field of a
subscript late, are evaluated in the same way, before the first conversion or
getter (`TyEnv.waits`). What such a call reads in the step in which the
getters are called is then read in its turn (`loadFirst`, `loadElems`).

A value that a returned pointer points to is kept in a hidden variable in the
same way (`keepValues`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Evaluates `e` now, into a hidden variable, and gives what stands for it:
the variable's value moved out, a reference bound to the one that `e`
returns, or `None` when it returns nothing. -/
def BodyScope.save (sc : BodyScope) (e : Expr) : LowerM Expr := do
  let env := (← get).env
  let (e', t) := inferExpr sc.prog env .unknown e
  let h ← hiddenName
  if t == some .noneType then
    sc.emit (exprStmt e)
    pure (.call noneCall [])
  else if env.refResult sc.prog e' then
    sc.emit (.refDecl h e)
    pure (.place (.var h))
  else
    sc.emit (.decl h .unknown (some e))
    sc.heldValue h

mutual
/-- The place `p` with the calls and the indices that locate it evaluated
now. The index of a subscript read late waits (`lateBase`), and so does its
getter, but that of a subscript with no setter is called now, and an element
of a field that a getter gives is located now. -/
def BodyScope.hoistPlace (sc : BodyScope) : Place → LowerM Place
  | .var x => pure (.var x)
  | .field p f => do pure (.field (← sc.hoistPlace p) f)
  | .transferred p => do pure (.transferred (← sc.hoistPlace p))
  | .index p i => do
    let q ← sc.hoistPlace p
    let env := (← get).env
    let i' ← sc.hoist i
    let i' ← if fixedIndex i || lateBase sc.prog env p (getterOf i) || !(i' matches .place _) then pure i'
      else sc.save i'
    let env := (← get).env
    if env.lateField sc.prog q && !lateBase sc.prog env q (getterOf i) then
      let h ← hiddenName
      sc.emit (.refDecl h (.place (.index q i')))
      pure (.var h)
    else if getterSubscript sc.prog env (.index q i') && !lateBase sc.prog env q (getterOf i) then
      match ← sc.save (.place (.index q i')) with
      | .place p => pure p
      | .transfer p => pure (.transferred p)
      | _ => pure (.index q i')
    else pure (.index q i')
  | .deref key e => do
    match ← sc.save e with
    | .place p => pure p
    | .transfer p => pure (.transferred p)
    | e => pure (.deref key e)

/-- The operand `e` with what it evaluates before a later one evaluated
now: its calls, but not the places that it reads, nor the literals. -/
def BodyScope.hoist (sc : BodyScope) : Expr → LowerM Expr
  | .place p => do
    let p ← sc.hoistPlace p
    if let .transferred (.var h) := p then
      if isCondValue p then return ← sc.heldValue h
    let env := (← get).env
    match (inferExpr sc.prog env .unknown (.place p)).1 with
    | .call f _ => if lateGetter sc.prog f then pure (.place p) else sc.save (.place p)
    | _ => pure (.place p)
  | .transfer p => do pure (.transfer (← sc.hoistPlace p))
  | .list .unknown es => do pure (.list .unknown (← sc.hoistAll es))
  | .call "$tuple" es => do pure (.call tupleCall (← sc.hoistAll es))
  | .call "$dict" es => do pure (.call dictCall (← sc.hoistAll es))
  | .call "$setOf" es => do pure (.call setCall (← sc.hoistAll es))
  | .call "$none" es => pure (.call noneCall es)
  | .call "$attribute" es => pure (.call attributeCall es)
  | .str s => pure (.str s)
  | .funRef f => pure (.funRef f)
  | .call f (.place q :: es) => do
    if isBoundIndices f then return .call (withoutTurns f) (inTurn (indexTurns f) ((← sc.hoist (.place q)) :: (← sc.hoistAll es)))
    -- The getter of a subscript with several indices is read late too.
    if lateGetter sc.prog ((boundName? f).getD f) then
      let q ← sc.hoistPlace q
      pure (.call f (.place q :: (← sc.hoistAll es)))
    else if standsAsWritten f then pure (.call f (.place q :: es)) else sc.save (.call f (.place q :: es))
  | .call f es => do
    if isBoundIndices f then return .call (withoutTurns f) (inTurn (indexTurns f) (← sc.hoistAll es))
    if standsAsWritten f || constantArg (.call f es) || madeConstant (.call f es) then pure (.call f es) else sc.save (.call f es)
  | e => if constantArg e || madeConstant e then pure e else sc.save e

/-- Each of the operands `es` as `hoist` gives it, in order. -/
def BodyScope.hoistAll (sc : BodyScope) : List Expr → LowerM (List Expr)
  | [] => pure []
  | e :: es => do
    let e ← sc.hoist e
    pure (e :: (← sc.hoistAll es))
end

/-- The arguments `es` of a call of the library, in the order of its parameters,
each evaluated now in the order of the text, in which `places` gives the place of
each (`turnedLibrary`). -/
def BodyScope.hoistTurned (sc : BodyScope) (places : List Expr) (es : List Expr) : LowerM (List Expr) := do
  let rank (i : Nat) : Int := match places[i]? with
    | some (.int k) => k
    | _ => es.length
  let turns := (List.range es.length).mergeSort fun i j => rank i ≤ rank j
  let made ← turns.mapM fun i => do
    let (x, e) := splitKeyword (es.getD i (.bool false))
    let e ← sc.hoist e
    pure (i, x.elim e (keywordArg · e))
  pure ((List.range es.length).zip es |>.map fun (i, e) => (made.lookup i).getD e)

/-- The elements `es` of a literal, with each place read now, in its turn, and
the getter of a field of a subscript read late called in its turn too. -/
def BodyScope.loadElems (sc : BodyScope) (es : List Expr) : LowerM (List Expr) := do
  let env := (← get).env
  es.mapM fun a => do
    let h ← hiddenName
    match a with
    | .place p =>
      if env.lateField sc.prog p then
        sc.emit (.refDecl h a)
        return .place (.var h)
    | .transfer _ | .call .. => pure ()
    | _ => return a
    sc.emit (.decl h .unknown (some a))
    sc.heldValue h

/-- The elements `es` of a literal as `loadElems` gives them, with the
fields of the subscripts read late then read in their order. -/
def BodyScope.loadTuple (sc : BodyScope) (es : List Expr) : LowerM (List Expr) := do
  let env := (← get).env
  (es.zip (← sc.loadElems es)).mapM fun (raw, e) => do
    let late := match raw with
      | .place p => env.lateField sc.prog p
      | _ => false
    if !late then return e
    let h ← hiddenName
    sc.emit (.decl h .unknown (some e))
    sc.heldValue h

/-- The literal `e` with its elements evaluated, and then read as `loadTuple`
says. -/
def BodyScope.loadLiteral (sc : BodyScope) (e : Expr) : LowerM Expr := do
  if !(← get).env.mixedLiteral sc.prog e then return e
  match ← sc.hoist e with
  | .list t es => do pure (.list t (← if (← get).env.mixedElems sc.prog es then sc.loadTuple es else pure es))
  | e => pure e

/-- The place `p`, a part of a value that a pointer keeps, with that value in
a hidden variable of the type `t`, when it is the whole of it. -/
def BodyScope.keepPlace (sc : BodyScope) (p : Place) (t : Ty := .unknown) : LowerM Place := do
  let some (e, part) := (← get).env.madePart? sc.prog p | sc.hoistPlace p
  let e ← match e with
    | .place (.index q i) => do
      let q ← sc.hoistPlace q
      pure (.place (.index q (← sc.hoist i)))
    | e => pure e
  let h ← hiddenName
  sc.emit (.decl h (if part (.var h) == .var h then t else .unknown) (some e))
  sc.hoistPlace (part (.var h))

/-- The argument `e` of the parameter `prm`, with its value in a hidden variable, or
what it shows when it is a view (`TyEnv.viewedValue?`). -/
def BodyScope.keepValue (sc : BodyScope) (prm : Param) : Expr → LowerM Expr
  | .place p => do pure (.place (← sc.keepPlace p (keptTy prm)))
  | e => do
    let h ← hiddenName
    if isHeldView prm.ty then
      if let some (v, view) := (← get).env.viewedValue? sc.prog e then
        sc.emit (.decl h .unknown (some v))
        return view (.var h)
    sc.emit (.decl h (keptTy prm) (some e))
    pure (.place (.var h))

/-- The operands `es` of the call `e`, with those that it reads before it calls
a getter for a field (`TyEnv.loadedFirst`), or makes a later argument in its
turn (`turnsBefore`), read now, in their order, and those
with a parameter in `kept` in hidden variables, which a pointer keeps. An argument for
`*xs` moves into its hidden variable, as it does into the pack. -/
def BodyScope.loadFirst (sc : BodyScope) (e : Expr) (es : List Expr) (kept : List (Option Param) := []) :
    LowerM (List Expr) := do
  let env := (← get).env
  let keeps := kept.map Option.isSome
  let turns := if seesTurns sc.prog then turnsBefore es (env.argumentSteps sc.prog e es) else []
  if !env.loadsWait sc.prog e es && !keeps.any id && turns.isEmpty then return es
  let first := env.loadedFirst sc.prog e es keeps
  let prms := env.operandParams sc.prog e
  es.zipIdx.mapM fun (a, i) => do
    if let some prm := kept.getD i none then return ← sc.keepValue prm a
    let a ← sc.loadLiteral a
    let h ← if a matches .place _ && prms[i]?.any (fun p => p.conv == .owned && !standsForPack p.name) then turnName else hiddenName
    if first.getD i false || turns.getD i false then
      sc.emit (.decl h (turnTy sc.prog ((prms[i]?.map (·.ty)).getD .unknown) a) (some a))
      sc.heldValue h
    else if i < first.length && env.latePart sc.prog a then
      sc.emit (.refDecl h a)
      pure (.place (.var h))
    else pure a

/-- The operand `a` of the type `t` evaluated now (`hoist`). A tuple that is no
tuple of places is made now too, and so one in a list literal. -/
def BodyScope.hoistMade (sc : BodyScope) (t : Ty) (a : Expr) : LowerM Expr := do
  let made (t : Ty) (a : Expr) : LowerM Expr := do
    let env := (← get).env
    if (env.bracesHold? sc.prog t a).isSome then match a with
      | .call "$braced" [.call f es] => return .call bracedCall [.call f (← sc.hoistAll es)]
      | .call f es => return .call f (← sc.hoistAll es)
      | _ => pure ()
    let tuple := a matches .call "$tuple" _ && seesTurns sc.prog && !(← get).env.tupleOfPlaces sc.prog a
    let a ← sc.hoist a
    if !tuple then return a
    let h ← hiddenName
    sc.emit (.decl h ((heldTy? sc.prog t).getD t) (some a))
    sc.heldValue h
  match a with
  | .list .unknown es => do pure (.list .unknown (← es.mapM (made (TyEnv.listSteps.elementTy t))))
  | a => made t a

/-- The arguments `es` of the call `e`, each evaluated now (`hoistMade`). -/
def BodyScope.hoistArgs (sc : BodyScope) (e : Expr) (es : List Expr) : LowerM (List Expr) := do
  let prms := (← get).env.operandParams sc.prog e
  es.zipIdx.mapM fun (a, i) => sc.hoistMade ((prms[i]?.map (·.ty)).getD .unknown) a

/-- The arguments `es` of the call `e`, each evaluated now when a conversion
or a getter of one waits for another (`TyEnv.waits`). -/
def BodyScope.beforeConversions (sc : BodyScope) (e : Expr) (es : List Expr) : LowerM (List Expr) := do
  if (← get).env.waits sc.prog e then sc.loadFirst e (← sc.hoistArgs e es) else pure es

/-- The elements `es` of a literal, of the types `ts`, with those that it loads
before it makes a later tuple of places in its turn read now. A list literal
whose type is expected is made now, before those. `read` evaluates an element
that is a subscript read late, whose getter is called in the turn of the element. -/
def BodyScope.elementTurns (sc : BodyScope) (read : Ty → Expr → LowerM Expr) (ts : List Ty) (es : List Expr) :
    LowerM (List Expr) := do
  let typed i := ts.getD i .unknown != .unknown
  if !seesTurns sc.prog || !(← get).env.elementsTurn sc.prog es (typed 0) then return es
  let es ← es.zipIdx.mapM fun (a, i) => do
    let a ← read (ts.getD i .unknown) (← sc.hoistMade (ts.getD i .unknown) a)
    if !(typed i && a matches .list _ (_ :: _)) then return a
    let h ← hiddenName
    sc.emit (.decl h (ts.getD i .unknown) (some a))
    sc.heldValue h
  let turns := turnsBefore es ((← get).env.elementSteps sc.prog es)
  es.zipIdx.mapM fun (a, i) => do
    if !turns.getD i false then return a
    let h ← elementName a
    sc.emit (.decl h (ts.getD i .unknown) (some a))
    sc.heldValue h

/-- The operator `op` on the operands `a` and `b`, evaluated now where a
conversion waits for them (`beforeConversions`, #2047). -/
def BodyScope.lowerOperands (sc : BodyScope) (op : BinOp) (a b : Expr) : LowerM Expr := do
  match ← sc.beforeConversions (.binary op a b) [a, b] with
  | [a, b] => pure (.binary op a b)
  | _ => pure (.binary op a b)

/-- The operands `es` of an operation, each evaluated now when the getter of
one waits for another (`TyEnv.gettersWait`). -/
def BodyScope.beforeGetters (sc : BodyScope) (es : List Expr) : LowerM (List Expr) := do
  if (← get).env.gettersWait sc.prog es then sc.hoistAll es else pure es

/-- The callee `f` and its arguments `es`, once they are evaluated, in the
order of the parameters, whatever the order of the text (`calleeTurns`). -/
def inParamOrder (f : Name) (es : List Expr) : Name × List Expr :=
  match boundName? f with
  | some g => let (ts, g) := calleeTurns g
    (boundCallee g, inTurn ts es)
  | none => (f, es)

/-- The arguments `es` of a call that gives a pointer: those with a parameter
in `made` in hidden variables, those before them evaluated now. When what the
getter of a subscript read late gives is among them, or is the receiver
(`late`), all are evaluated now, and the getter waits for `loadKept`. -/
def BodyScope.keepValues (sc : BodyScope) (made : List (Option Param)) (es : List Expr) (late : Bool := false) :
    LowerM (List Expr) := do
  let env := (← get).env
  let waits := (made.zip es).any fun (prm, e) => prm.isSome && env.madeLate sc.prog e
  let last := if late || waits then es.length else (made.reverse.dropWhile Option.isNone).length
  es.zipIdx.mapM fun (e, i) => do
    if i ≥ last then return e
    match made.getD i none with
    | some prm => if env.madeLate sc.prog e then sc.hoist e else sc.keepValue prm e
    | none => sc.hoist e

/-- The arguments `es` of the call `e` as `keepValues` gives them, with those
that wait for a getter in hidden variables, and what the call reads before that
getter (`loadFirst`). -/
def BodyScope.loadKept (sc : BodyScope) (made : List (Option Param)) (e : Expr) (es : List Expr) :
    LowerM (List Expr) := do
  let env := (← get).env
  sc.loadFirst e es ((made.zip es).map fun (prm, e) => prm.filter fun _ => env.madeLate sc.prog e)

/-- The call of the method `m` of the place `q` with the arguments `es`, which
gives a pointer to a value that no variable holds: to that of the receiver
when `self` tells so, and to those of `made`. -/
def BodyScope.keepMethod (sc : BodyScope) (self : Bool) (made : List (Option Param)) (q : Place) (m : Name)
    (es : List Expr) : LowerM Expr := do
  let late := self && (← get).env.madeLate sc.prog (.place q)
  let reads := self && (← get).env.receivesRef sc.prog (.method q m es)
  let q ← if self && !late then sc.keepPlace q else sc.hoistPlace q
  let es ← sc.keepValues made es late
  let env := (← get).env
  let q ← if late then sc.keepPlace q
    else if env.lateRead sc.prog q && (made.zip es).any fun (prm, e) => prm.isSome && env.madeLate sc.prog e then do
      let h ← hiddenName
      sc.emit (if env.lateField sc.prog q then .refDecl h (.place q) else .decl h .unknown (some (.place q)))
      pure (.var h)
    else pure q
  let e := .method q m (← sc.loadKept made (.method q m es) es)
  pure ((← get).env.readingValue sc.prog reads made e)

/-- The call of `f` with the arguments `es`, evaluated now where a
conversion waits for them (`beforeConversions`), but for the constants. What is
left of the call is then in the order of the parameters, whatever the order of
the text, with the constants last (`constantTurns`). -/
def BodyScope.lowerCall (sc : BodyScope) (f : Name) (es : List Expr) : LowerM Expr := do
  let (_, made) := (← get).env.pointedValues sc.prog (.call f es)
  if !made.isEmpty then
    let es ← sc.keepValues made es
    let e := .call f (← sc.loadKept made (.call f es) es)
    return (← get).env.readingValue sc.prog false made e
  if !(← get).env.waits sc.prog (.call f es) then return .call f es
  let es ← sc.hoistArgs (.call f es) es
  let (f, es) := match boundName? f with
    | some g => let (ts, g) := calleeTurns g
      let order := constantTurns ts es
      let es := inTurn ts es
      if order == List.range es.length then (boundCallee g, es)
      else (boundCallee (turnedCallee order g), order.filterMap (es[·]?))
    | none => (f, es)
  if f == tupleCall && (← get).env.mixedTuple sc.prog es then return .call f (← sc.loadTuple es)
  pure (.call f (← sc.loadFirst (.call f es) es))

/-- Whether the comparison `e` takes its right operand `var`. -/
def BodyScope.ownsRight (sc : BodyScope) (env : TyEnv) (e : Expr) : Bool :=
  match (inferExpr sc.prog env .unknown e).1 with
  | .call f _ => ((findCallee sc.prog f).bind (·.params[1]?)).any (·.conv == .owned)
  | _ => false

/-- The two uses of the operand `e` that two comparisons of a chain borrow,
the first, by `compare`, and the last, once `e` is evaluated (#1819). A literal has no type
of its own, and a getter that is read late runs for each. A comparison that takes a
transfer `var` leaves nothing for the next one, and a list literal that is the
`second` operand is an array for the next one. Braces with names are the error of the first one. -/
def BodyScope.twoUses (sc : BodyScope) (second : Bool) (compare : Expr → Expr) (e : Expr) : LowerM (Expr × Expr) := do
  if isUntypedMember e && !startsExpected e then return (e, e)
  let e ← sc.hoist e
  let env := (← get).env
  match e with
  | .transfer p => pure (if sc.ownsRight env (compare e) then e else .place p, e)
  | .place (.transferred p) => pure (if sc.ownsRight env (compare e) then e else .place p, e)
  | .list .unknown _ =>
    if !second then return (e, e)
    let h ← hiddenName
    sc.emit (.decl h .unknown (some e))
    pure (e, ← sc.heldValue h)
  | e => pure (e, e)

/-- The operand `e` of the comparison `test`, on its `right` or its left. As `.c`, it is
a member of the type that the other operand has for it (`besideMember`). -/
def BodyScope.beside (sc : BodyScope) (test : Expr) (right : Bool) (e : Expr) : LowerM Expr := do
  let env := (← get).env
  match test with
  | .binary op a b => if !startsExpected e then return e else
    let t := besideMember sc.prog op (!right) (inferExpr sc.prog env .unknown (if right then a else b)).2 e
    pure (inferExpr sc.prog env t e).1
  | _ => pure e

/-- The operand `e`, evaluated now, before the operands `later`. A comprehension in one of these may change
a list, so an element of a list is found now too and read through a reference, which such a change ends. -/
def BodyScope.hoistBefore (sc : BodyScope) (later : List Expr) (e : Expr) : LowerM Expr := do
  let e ← sc.hoist e
  let .place (.index p _) := e | return e
  unless later.any (Expr.names compCall) && (← get).env.placeTy sc.prog p matches some (.list _) do return e
  let h ← hiddenName
  sc.emit (.refDecl h e)
  pure (.place (.var h))

end MojoGrimoire.Parse
