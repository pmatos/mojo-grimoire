import MojoGrimoire.Check.Reach
import MojoGrimoire.Parse.Assigned
import MojoGrimoire.Parse.BindCalls
import MojoGrimoire.Parse.ConversionOrder
import MojoGrimoire.Parse.InferLine

/-!
Statements that run before the statement being read (#1753).

An expression whose value takes statements of its own to make, as that of a
conditional does (`MojoGrimoire.Parse.BodyScope.lower`), has them added here,
one by one, with the types in scope after each. Hidden variables hold what they
compute. What the expression evaluates earlier is evaluated in the same way
first (`BodyScope.hoist`), so that the order of the text stays.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The types in scope, and the inferred statements made so far, the last
first. -/
structure Lowering where
  env : TyEnv
  done : List Stmt := []

/-- A step that may add statements before the one that is read. -/
abbrev LowerM := StateM Lowering

/-- Adds the statement `s`, once inferred, before the statements `rest` of its
block. -/
def BodyScope.emitBefore (sc : BodyScope) (s : Stmt) (rest : List Stmt) : LowerM Unit :=
  modify fun st =>
    let (ss, env) := sc.inferLine st.env s rest
    { env, done := ss.reverse ++ st.done }

/-- Adds the statement `s`, once inferred. -/
def BodyScope.emit (sc : BodyScope) (s : Stmt) : LowerM Unit := sc.emitBefore s []

/-- The statements that `m` adds, as a block of their own. -/
def asBlock (m : LowerM Unit) : LowerM (List Stmt) := do
  let outer ← get
  set { outer with done := [] }
  m
  let block := (← get).done.reverse
  set outer
  pure block

/-- A name for a hidden variable, which no other in scope has. -/
def hiddenName : LowerM Name := do pure (condMark ++ toString (← get).env.vars.length)

/-- The value of the hidden variable `h`, moved out of it, or read when its
type is passed by value. -/
def BodyScope.heldValue (sc : BodyScope) (h : Name) : LowerM Expr := do
  let byValue := ((← get).env.lookup h).any (byValueIn sc.prog)
  pure (if byValue then .place (.transferred (.var h)) else .transfer (.var h))

/-- The type of the expression `e` where `exp` is expected, before it
converts to that type. -/
def BodyScope.typeOf (sc : BodyScope) (env : TyEnv) (exp : Ty) (e : Expr) : Option Ty :=
  let r := inferOwn sc.prog env exp (onceAssigned e)
  (materialized r.1 r.2).filter (· != .unknown)

mutual
/-- Whether evaluating the place `p` makes the value of a conditional. -/
def Place.splits (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ => false
  | .field p _ | .transferred p => Place.splits prog env p
  | .index p i => Place.splits prog env p || Expr.splits prog env i
  | .deref _ e => Expr.splits prog env e

/-- Whether evaluating the expression `e` makes the value of a conditional,
one that is no reference to two places, or runs a call whose conversions
wait for its arguments (`TyEnv.waits`). -/
def Expr.splits (prog : Program) (env : TyEnv) : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false
  | .place p | .transfer p | .copy p => Place.splits prog env p
  | .call "$if" [c, a, b] => (env.picked prog a b).isNone || Expr.splits prog env c
  | .call "$chain" _ | .call "$assign" _ | .call "$listcomp" _ => true
  | .call f es => Expr.listSplits prog env es || env.waits prog (.call f es)
  | .list _ es | .listInit _ es => Expr.listSplits prog env es
  | .method p m es => Place.splits prog env p || Expr.listSplits prog env es || env.waits prog (.method p m es)
  | .callValue _ c es => Expr.splits prog env c || Expr.listSplits prog env es
  | .unary _ a | .temp _ a | .withDrops a .. => Expr.splits prog env a
  | .binary _ a b => Expr.splits prog env a || Expr.splits prog env b

/-- Whether one of the expressions `es` makes the value of a conditional. -/
def Expr.listSplits (prog : Program) (env : TyEnv) : List Expr → Bool
  | [] => false
  | e :: es => Expr.splits prog env e || Expr.listSplits prog env es
end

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
now. The index of a subscript read late waits (`lateBase`). -/
def BodyScope.hoistPlace (sc : BodyScope) : Place → LowerM Place
  | .var x => pure (.var x)
  | .field p f => do pure (.field (← sc.hoistPlace p) f)
  | .transferred p => do pure (.transferred (← sc.hoistPlace p))
  | .index p i => do
    let q ← sc.hoistPlace p
    let env := (← get).env
    let i' ← sc.hoist i
    if (constInt i).isSome || lateBase sc.prog env p || !(i' matches .place _) then pure (.index q i')
    else pure (.index q (← sc.save i'))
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
    let env := (← get).env
    match (inferExpr sc.prog env .unknown (.place p)).1 with
    | .call f _ => if lateGetter sc.prog f then pure (.place p) else sc.save (.place p)
    | _ => pure (.place p)
  | .transfer p => do pure (.transfer (← sc.hoistPlace p))
  | .list .unknown es => do pure (.list .unknown (← sc.hoistAll es))
  | .call "$tuple" es => do pure (.call tupleCall (← sc.hoistAll es))
  | .call "$none" es => pure (.call noneCall es)
  | .str s => pure (.str s)
  | .funRef f => pure (.funRef f)
  | .call f (.place q :: es) => do
    -- The getter of a subscript with several indices is read late too.
    if lateGetter sc.prog ((boundName? f).getD f) then
      let q ← sc.hoistPlace q
      pure (.call f (.place q :: (← sc.hoistAll es)))
    else sc.save (.call f (.place q :: es))
  | e => if constantArg e then pure e else sc.save e

/-- Each of the operands `es` as `hoist` gives it, in order. -/
def BodyScope.hoistAll (sc : BodyScope) : List Expr → LowerM (List Expr)
  | [] => pure []
  | e :: es => do
    let e ← sc.hoist e
    pure (e :: (← sc.hoistAll es))
end

/-- The arguments `es` of the call `e`, each evaluated now when a conversion
of one waits for another (`TyEnv.waits`). -/
def BodyScope.beforeConversions (sc : BodyScope) (e : Expr) (es : List Expr) : LowerM (List Expr) := do
  if (← get).env.waits sc.prog e then sc.hoistAll es else pure es

/-- The call of `f` with the arguments `es`, evaluated now where a
conversion waits for them (`beforeConversions`). What is left of the call
is then in the order of the parameters, whatever the order of the text
(`calleeTurns`). -/
def BodyScope.lowerCall (sc : BodyScope) (f : Name) (es : List Expr) : LowerM Expr := do
  if !(← get).env.waits sc.prog (.call f es) then return .call f es
  let es ← sc.hoistAll es
  pure (match boundName? f with
    | some g => let (ts, g) := calleeTurns g
      .call (boundCallee g) (inTurn ts es)
    | none => .call f es)

/-- Whether the inferred arm `e` is a value that a call or an operation
makes, and not a place, a transfer, a constant or a reference. -/
def madeByCall (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  match e with
  | .place _ | .transfer _ => false
  | e => !constantArg e && !env.refResult prog e

/-- Gives the value of the arm `e` of a conditional of the type `t` to
`put`: at once when it is a place, and otherwise once it is made, or
converted by an initializer, in a variable of its own, also when it names the variable `target`, which `put`
changes. -/
def BodyScope.giveArm (sc : BodyScope) (put : Expr → LowerM Unit) (target : Option Name) (t : Ty)
    (e : Expr) : LowerM Unit := do
  let env := (← get).env
  let (e', u) := inferExpr sc.prog env .unknown e
  let own := target.any fun x => Expr.names x e
  let converts := (u.bind (implicitInit? sc.prog · t)).isSome
  if t == .noneType || !own && !madeByCall sc.prog env e' && (u == some t || constantArg e' && !converts) then put e
  else
    let h ← hiddenName
    sc.emit (.decl h t (some e))
    put (.transfer (.var h))

/-- What the hidden variable of a comprehension of the type `t` starts as: the
value that the type makes without an argument. A type that has none has no
`append` either. -/
def emptyValue : Ty → Option Expr
  | .list u => some (.list (.list u) [])
  | .struct s => some (.call s [])
  | _ => none

/-- Whether a value of the type `t` has a method `append` that takes one
value. -/
def appends (prog : Program) (t : Ty) : Bool :=
  t matches .list _ || (methodSig prog t "append" 1) matches .ok _

/-- What `m` gives, with nothing that it adds kept. -/
def dryRun {α : Type} (m : LowerM α) : LowerM α := do
  let before ← get
  let r ← m
  set before
  pure r

/-- The type of the elements of the literals of the type `t`. -/
def elementsOf (prog : Program) (t : Ty) (n : Nat) : List Ty :=
  match t with
  | .list u | .array u _ => List.replicate n u
  | t => (tupleTypes? prog t).getD []

/-- The two uses of the operand `e` that two comparisons of a chain borrow,
the first and the last, once `e` is evaluated (#1819). A literal has no type
of its own, and a getter that is read late runs for each. -/
def BodyScope.twoUses (sc : BodyScope) (e : Expr) : LowerM (Expr × Expr) := do
  match ← sc.hoist e with
  | .transfer p => pure (.place p, .transfer p)
  | .place (.transferred p) => pure (.place p, .place (.transferred p))
  | e => pure (e, e)

/-- The use of the second operand `e` of a chain that the comparisons after
the first take, once the first has run, given its two uses as a borrowed one
(`twoUses`): the value of a place is moved or copied into a hidden variable,
by a getter too, and any other stays as it is. -/
def BodyScope.keepSecond (sc : BodyScope) (e : Expr) : LowerM Expr := do
  match e with
  | .place (.transferred _) => pure e
  | .place _ =>
    let h ← hiddenName
    sc.emit (.decl h .unknown (some e))
    sc.heldValue h
  | e => pure e

/-- The value of a chain whose first comparison is `e` and whose last operand so
far is `middle`, before the comparisons `links`, when each comparison is one of
literals. -/
def BodyScope.literalChain? (sc : BodyScope) (env : TyEnv) (e middle : Expr) (links : List Expr) : Option Bool :=
  let first := match flowLiteral (inferExpr sc.prog env .unknown e).1 with
    | some (.boolean x) => some x
    | _ => none
  match links with
  | [] => first
  | .binary op _ b :: links => first.bind fun x => (sc.literalChain? env (.binary op middle b) b links).map (x && ·)
  | _ => none

/-- The parts of the conditional `e`, if it is one that makes a value. -/
def valueConditional? (prog : Program) (env : TyEnv) : Expr → Option (Expr × Expr × Expr)
  | .call "$if" [c, a, b] =>
    if (env.picked prog a b).isNone && (env.pickedAfter prog a b).isNone then some (c, a, b) else none
  | _ => none

/-- The type of the value that the conditional `e` makes where the type `exp` is
expected, when it can be made in place: any other than `None`, and no other than
`exp` where one is. -/
def BodyScope.typeInPlace? (sc : BodyScope) (env : TyEnv) (exp : Ty) (e : Expr) : Option Ty := do
  let t ← sc.typeOf env exp e
  guard (t != .noneType && (exp == .unknown || t == exp))
  pure t

/-- Whether an assignment to the place `p` stores into it directly: it is a
variable, what a returned reference points to, or a field or an element of
one that no setter writes, whose index runs no call. -/
def storesDirectly (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ => true
  | .field p _ => storesDirectly prog env p
  | .index p i => storesDirectly prog env p && !lateBase prog env p &&
      (declaredMethod prog (env.placeTy prog p) "__getitem__").isNone &&
      !exprRunsCall (inferExpr prog env .unknown i).1
  | .deref _ e => env.refResult prog (inferExpr prog env .unknown e).1
  | _ => false

/-- Assigns `e` to the place `p` of the type `t`, and gives the value of the
assignment (#1819): the place, or for a type passed by value what was assigned. -/
def BodyScope.assignTo (sc : BodyScope) (p : Place) (t : Ty) (e : Expr) : LowerM Expr := do
  if !registerValue sc.prog t then
    sc.emit (.assign p e)
    return .place p
  let h ← hiddenName
  sc.emit (.decl h t (some e))
  sc.emit (.assign p (.place (.var h)))
  sc.heldValue h

end MojoGrimoire.Parse
