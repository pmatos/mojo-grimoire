import MojoGrimoire.Parse.EitherValues
import MojoGrimoire.Parse.Raised
import MojoGrimoire.Parse.ManyUpdates
import MojoGrimoire.Parse.ComprehensionTypes
import MojoGrimoire.Parse.ComprehensionPlace

/-!
The statements that hold conditional expressions (#1753).

The value of a conditional that initializes a variable, is assigned or is
returned is made in place: each branch declares nothing more, and gives the
variable, the place or the result the value of its arm. It is made in a
hidden variable first when it converts, when the place is an element that a
setter writes, or when the statement does anything else with it
(`MojoGrimoire.Parse.BodyScope.lower`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The conditional `e` that makes a value of the type `t`, of which the
type `exp` is expected, with that type: any other `t` than `None`, and no
other than `exp` where one is. -/
def BodyScope.madeInPlace? (sc : BodyScope) (env : TyEnv) (exp : Ty) (e : Expr) :
    Option (Ty × Expr × Expr × Expr) := do
  let parts ← valueConditional? sc.prog env e
  let (e, env) := (Expr.visit sc.typedStandIn e).run env
  let t ← sc.typeInPlace? env exp e
  pure (t, parts)

/-- The parts of the place `p = q[i]`, when `p = e` calls a setter whose
arguments are converted after `e` has the type given (`TyEnv.storedAs`). -/
def storedAs? (prog : Program) (env : TyEnv) (p : Place) (e : Expr) : Option (Place × Expr × Ty) :=
  match p with
  | .index q i => (env.storedAs prog q i e).map fun t => (q, i, t)
  | _ => none

/-- Whether `p op= e` calls the getter once, and stores what the operator gives
with one call of the setter: `p` is a number that a getter reads and a setter
writes (`lateElement`), with several indices or with one that a getter gives or that the setter converts
again (`TyEnv.convertsIndex`). -/
def TyEnv.storesNumber (prog : Program) (env : TyEnv) (p : Place) : Bool :=
  lateElement prog env p && (env.lateIndex prog p || match p with
    | .index q i => severalIndices i || hasConversions prog &&
        match declaredMethod prog (env.placeTy prog q) (getterOf i), declaredMethod prog (env.placeTy prog q) (setterOf i) with
        | some (_, getter), some (_, setter) => env.convertsIndex prog getter setter (indexValues i) []
        | _, _ => false
    | _ => false)

/-- The type of the variable that a declaration with the type `t` and a value makes, where
`t` is a view of what a variable in scope holds: the value has the type `t`, and
the variable is a view as any other. -/
def declaredView? (env : TyEnv) : Ty → Option Ty
  | .listIter t (.held k (.parts ps)) =>
    if !ps.isEmpty && ps.all fun p => (env.lookup p.root).isSome then
      some (.listIter t (.view (match k with
        | .changing => .changing
        | .reading => .reading
        | _ => .inferred)))
    else none
  | _ => none

/-- The simple statement `s` once the values of the conditionals in it are
made, if any is left to do. -/
def BodyScope.lowerStmt (sc : BodyScope) (s : Stmt) : LowerM (List Stmt) := do
  let env := (← get).env
  let prog := sc.prog
  match s with
  | .decl x t (some e) =>
    let exp := env.collectionType prog false t
    if x != "_" && !isUnpacked x && (env.lookup x).isNone && !Expr.names x e then
      if let some f ← sc.filling? exp e then
        sc.emit (.decl x f.ty (some f.start))
        sc.fill (.var x) f
        return []
    match (if x == "_" || isUnpacked x then none else sc.madeInPlace? env exp e) with
    | some (u, c, a, b) =>
      sc.emit (.decl x u none)
      sc.choose (fun e => sc.emit (.assign (.var x) e)) none u c a b
      pure []
    | none =>
      let e ← sc.loadLiteral (← sc.lower exp e)
      let some view := (if x == "_" then none else declaredView? env t) | pure [.decl x t (some e)]
      let h ← hiddenName
      sc.emit (.decl h t (some e))
      pure [.decl x view (some (.place (.var h)))]
  | .refDecl x e =>
    if !isUnpacked x && (env.lookup x).isNone && !Expr.names x e then
      if let some f ← sc.filling? .unknown e then
        sc.emit (.decl x f.ty (some f.start))
        modify fun st => { st with env := { st.env with localRefs := x :: st.env.localRefs } }
        sc.fill (.var x) f
        return []
    match sc.madeInPlace? env .unknown e with
    | some (u, c, a, b) =>
      if registerValue prog u then
        let h ← hiddenName
        sc.emit (.decl h u none)
        sc.choose (fun e => sc.emit (.assign (.var h) e)) none u c a b
        return [.refDecl x (.place (.transferred (.var h)))]
      if isUnpacked x then pure [.refDecl x (← sc.lower .unknown e)] else
      sc.emit (.decl x u none)
      sc.choose (fun e => sc.emit (.assign (.var x) e)) none u c a b
      modify fun st => { st with env := { st.env with localRefs := x :: st.env.localRefs } }
      pure []
    | none => pure [.refDecl x (← sc.lower .unknown e)]
  | .assign p e =>
    if env.elementOfLate prog p then return [fixedElement] else
    if let some (q, t) := env.copiedOfValue? prog p then return fixedCopy q t else
    if env.locatedLast prog p || env.lateIndex prog p then
      let exp := env.takenTy prog p
      let p ← sc.lowerPlace (foundPlace prog env p e)
      let p ← if Expr.splits prog env e then sc.hoistPlace p else pure p
      sc.assignPart p (← sc.lower exp e)
      return []
    if let some (q, i, t) := storedAs? prog env p e then
      let q ← sc.hoistPlace (← sc.lowerPlace q)
      let i ← sc.hoist (← sc.lower .unknown i)
      let e ← sc.lower t e
      let h ← hiddenName
      sc.emit (.decl h t (some e))
      return [.assign (.index q i) (← sc.heldValue h)]
    let exp := env.takenTy prog p
    -- A setter takes the finished value.
    if let some f ← (if setsSubscript prog env p then pure none else sc.filling? exp e) then
      let p ← sc.hoistPlace (← sc.lowerPlace p)
      sc.emit (.assign p f.start)
      sc.fill p f
      return []
    match (if storesDirectly prog env p true then sc.madeInPlace? env exp e else none) with
    | some (u, c, a, b) =>
      let p ← if storesDirectly prog env p then pure p else sc.hoistPlace (← sc.lowerPlace p)
      sc.choose (fun e => sc.emit (.assign p e)) (some p) u c a b
      pure []
    | none =>
      -- What locates the place runs before the value.
      let p ← if Expr.splits prog env e then sc.hoistPlace (← sc.lowerPlace p) else pure p
      let e ← sc.loadLiteral (← sc.lower exp e)
      let p ← sc.lowerPlace p
      let own := match e with
        | .call "$if" [_, a, b] => Expr.names (splitPlace p).1 a || Expr.names (splitPlace p).1 b
        | _ => false
      let first := (targetCall p).any fun (_, t) => (t matches .call "$if" _) &&
        ((inferExpr prog env exp e).2.any (registerValue prog))
      -- The value's own errors come before that of a place which may not change.
      if isCondValue (.transferred (.var (splitPlace p).1)) then sc.emit (.discard e)
      if own || first then
        let h ← hiddenName
        sc.emit (.decl h .unknown (some e))
        pure [.assign p (← sc.heldValue h)]
      else pure [.assign p e]
  | .expr (.call "$raise" [.call "$if" [c, a, b]]) =>
    match (if env.errors.guarded || !(takesErrorType a || takesErrorType b) then none else env.errors.goal) with
    | some u =>
      let e ← sc.loadLiteral (← sc.lower u (.call condCall [c, a, b]))
      let h ← hiddenName
      sc.emit (.decl h u (some e))
      pure [.expr (.call raiseCallee [← sc.heldValue h])]
    | none => pure [.expr (← sc.lower .unknown (.call raiseCallee [.call condCall [c, a, b]]))]
  | .expr (.call f [.place p, e]) =>
    if (augOps.lookup f).isNone then pure [.expr (← sc.lower .unknown (.call f [.place p, e]))] else
    if env.elementOfLate prog p then return [fixedElement] else
    if let some (q, t) := env.copiedOfValue? prog p then return fixedCopy q t else
    if let some (q, args) := manyParts? prog env p then
      sc.updateMany f q args (sc.lower .unknown e)
      return []
    let p ← sc.lowerPlace p
    let p ← if Expr.splits prog (← get).env e then sc.hoistPlace p else pure p
    if env.locatedLast prog p then
      sc.augmentPart f p (← sc.lower .unknown e)
      return []
    match env.storesNumber prog p, augOps.lookup f with
    | true, some op =>
      let p := (← get).env.readAgain prog (← sc.hoistPlace p)
      let e ← sc.readFirst none (← sc.hoist (← sc.lower .unknown e))
      let h ← hiddenName
      sc.emit (.decl h .unknown (some (.binary op (.place p) e)))
      pure [.assign p (← sc.heldValue h)]
    | _, _ => pure [.expr (.call f [.place p, ← sc.lower .unknown e])]
  | .expr e =>
    if let some (t, e, q, args, value) := storesParts? e then
      let q ← sc.hoistPlace (← sc.lowerPlace q)
      let args ← args.mapM fun a => do
        let (x, a) := splitKeyword a
        let a ← sc.hoist (← sc.lower .unknown a)
        pure (x.elim a (keywordArg · a))
      let e ← sc.lower t e
      let h ← hiddenName
      sc.emit (.decl h t (some e))
      let v ← sc.heldValue h
      return [.expr (bindMethod prog (← get).env q "__setitem__" (args ++ [keywordArg value v]))]
    let r ← sc.lower .unknown e
    pure (if r matches .call "$none" [] then [] else [.expr r])
  | .discard e => pure [.discard (← sc.lower .unknown e)]
  | .print es => pure [.print (← sc.beforeConversions (.call "print" es) (← sc.lowerAll [] es))]
  | .ret (some e) =>
    match sc.madeInPlace? env sc.result e with
    | some (u, c, a, b) =>
      sc.choose (fun e => sc.emit (.ret (some e))) none u c a b
      pure []
    | none => pure [.ret (some (← sc.loadLiteral (← sc.lower sc.result e)))]
  | s => pure [s]

/-- Whether the simple statement `s` makes the value of a conditional,
assigns from or to one, which has an order of its own, or stores a value
before a setter converts it or its index. -/
def Stmt.splits (prog : Program) (env : TyEnv) : Stmt → Bool
  | .expr (.call f [.place p, e]) => Expr.splits prog env (.call f [.place p, e]) ||
      env.mixedLiteral prog (.call f [.place p, e]) || (augOps.lookup f).isSome &&
        (env.elementOfLate prog p || env.locatedLast prog p || env.storesNumber prog p || (manyParts? prog env p).isSome ||
          (env.copiedOfValue? prog p).isSome)
  | .expr (.call "$stores" _) => true
  | .decl _ t (some e) => (declaredView? env t).isSome || Expr.splits prog env e || env.mixedLiteral prog e
  | .refDecl _ e | .expr e | .discard e | .ret (some e) =>
    Expr.splits prog env e || env.mixedLiteral prog e
  | .assign p e => Place.splits prog env p || Expr.splits prog env e || env.mixedLiteral prog e || Place.names condCall p ||
      Expr.names condCall e || (storedAs? prog env p e).isSome || env.elementOfLate prog p || env.locatedLast prog p ||
      env.lateIndex prog p || (env.copiedOfValue? prog p).isSome
  | .print es => Expr.splits prog env (.call "print" es)
  | _ => false

/-- Adds the statement `s` as it is, though it declares a hidden variable of a
pattern, which would otherwise be read as one more pattern. -/
def BodyScope.emitPlain (sc : BodyScope) (s : Stmt) : LowerM Unit :=
  modify fun st =>
    let (s, env) := inferSimpleStmt sc.prog sc.result st.env s
    { env, done := s :: st.done }

/-- The tuple literal `e` that an unpacking assignment takes apart, with each
subscript read late among its elements (`placeOrPlaces`) read in its turn, and
the operands of the others evaluated in theirs. -/
def BodyScope.elementsInTurn (sc : BodyScope) (e : Expr) : LowerM Expr := do
  let env := (← get).env
  let whole : Expr → Bool
    | .place (.index q i) => env.storedBack sc.prog (.index q i)
    | _ => false
  match e with
  | .call "$tuple" es =>
    if !es.any whole then return e
    let es ← es.mapM fun e => do
      let read ← sc.hoist (← sc.lower .unknown e)
      if whole e then sc.valueNow .unknown read else pure read
    pure (.call tupleCall es)
  | e => pure e

/-- `lowerStmt` for the statement that holds the tuple `e`, of the type `t` if
the program writes it, in the hidden variable `h` of the pattern that starts
`rest`. What the places of the pattern keep comes before the value (`sc.kept`),
and a literal of places is built first, for its elements to be copied out. -/
def BodyScope.lowerPattern (sc : BodyScope) (h : Name) (t : Ty) (e : Expr) (rest : List Stmt) :
    LowerM (List Stmt) := do
  let ms := (patternSplit rest).1
  (keptTargets sc.prog (← get).env ms).forM sc.emitPlain
  let env := (← get).env
  if e matches .place _ || !placeOrPlaces sc.prog env (assigns ms) e then
    return ← sc.lowerStmt (.decl h t (some (← if assigns ms then sc.elementsInTurn e else pure e)))
  let exp := unpackedTy sc.prog env h t ms
  let all := h ++ "="
  sc.emitPlain (.decl all exp (some (← sc.lower exp e)))
  pure [.decl h t (some (.place (.var all)))]

/-- Infers the statement `s`, which holds no block, before the statements
`rest` of its block, with the values of the conditionals in it made first. -/
def BodyScope.inferMade (sc : BodyScope) (env : TyEnv) (s : Stmt) (rest : List Stmt) :
    List Stmt × TyEnv :=
  let (held, s) := env.eitherInStmt sc.prog s
  if !Stmt.splits sc.prog env s then sc.inferLine env s rest else
  let s := if Stmt.names compCall s then ((Stmt.visit (freshTargets clauseDepth) s).run env.vars.length).1 else s
  let pattern := match s with
    | .decl h t (some e) => if isUnpacked h && (unpackPart? e).isNone then some (h, t, e) else none
    | _ => none
  let sc := { sc with kept := pattern.isSome }
  let (left, st) := (do
    held.forM sc.emit
    match pattern with
    | some (h, t, e) => sc.lowerPattern h t e rest
    | none => sc.lowerStmt s).run { env }
  left.foldl (init := (st.done.reverse, st.env)) fun (ss, env) s =>
    let (here, env) := sc.inferLine env s rest
    (ss ++ here, env)

/-- `BodyScope.inferMade`, after a reference that the first operand of an `or` or an `and` returns is bound to a hidden
variable (`TyEnv.referredIn`). -/
def BodyScope.inferSimple (sc : BodyScope) (env : TyEnv) (s : Stmt) (rest : List Stmt) : List Stmt × TyEnv :=
  match env.referredIn sc.prog s with
  | none => sc.inferMade env s rest
  | some (r, put) =>
    let h := condMark ++ toString env.vars.length
    let s := put (.place (.var h))
    let (ss, env) := sc.inferMade env (.refDecl h r) (s :: rest)
    let (ss', env) := sc.inferMade env s rest
    (ss ++ ss', env)

/-- The statements that make the values of the conditionals in `e`, what a
block evaluates first, with the types in scope after them and what is left
of `e`. -/
def BodyScope.lowerHead (sc : BodyScope) (env : TyEnv) (e : Expr) : List Stmt × TyEnv × Expr :=
  let (held, e) := env.eitherIn sc.prog e
  if !Expr.splits sc.prog env e then ([], env, e) else
  let e := Id.run (Expr.visit (markedConditional 8) e)
  let e := if Expr.names compCall e then ((Expr.visit (freshTargets clauseDepth) e).run env.vars.length).1 else e
  let (e, st) := (do held.forM sc.emit; sc.lower .unknown e).run { env }
  (st.done.reverse, st.env, e)

end MojoGrimoire.Parse
