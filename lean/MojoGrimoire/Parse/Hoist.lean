import MojoGrimoire.Parse.BindCalls
import MojoGrimoire.Parse.PointerTemps
import MojoGrimoire.Parse.InferLine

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
    let i' ← if (constInt i).isSome || lateBase sc.prog env p || !(i' matches .place _) then pure i'
      else sc.save i'
    let env := (← get).env
    if env.lateField sc.prog q && !lateBase sc.prog env q then
      let h ← hiddenName
      sc.emit (.refDecl h (.place (.index q i')))
      pure (.var h)
    else if getterSubscript sc.prog env (.index q i') && !lateBase sc.prog env q then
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

/-- The elements `es` of a tuple literal as `loadElems` gives them, with the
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

/-- The literal `e` with its elements evaluated, and then read as `loadElems`
says. -/
def BodyScope.loadLiteral (sc : BodyScope) (e : Expr) : LowerM Expr := do
  if !(← get).env.mixedLiteral sc.prog e then return e
  match ← sc.hoist e with
  | .list t es => do pure (.list t (← if (← get).env.mixedElems sc.prog es then sc.loadElems es else pure es))
  | e => pure e

/-- The operands `es` of the call `e`, with those that it reads before it calls
a getter for a field (`TyEnv.loadedFirst`) read now, in their order. -/
def BodyScope.loadFirst (sc : BodyScope) (e : Expr) (es : List Expr) : LowerM (List Expr) := do
  let env := (← get).env
  if !env.loadsWait sc.prog e es then return es
  let first := env.loadedFirst sc.prog e es
  let prms := env.operandParams sc.prog e
  es.zipIdx.mapM fun (a, i) => do
    let a ← sc.loadLiteral a
    let h ← hiddenName
    if first.getD i false then
      sc.emit (.decl h ((prms[i]?.map (·.ty)).getD .unknown) (some a))
      sc.heldValue h
    else if i < first.length && env.latePart sc.prog a then
      sc.emit (.refDecl h a)
      pure (.place (.var h))
    else pure a

/-- The arguments `es` of the call `e`, each evaluated now when a conversion
or a getter of one waits for another (`TyEnv.waits`). -/
def BodyScope.beforeConversions (sc : BodyScope) (e : Expr) (es : List Expr) : LowerM (List Expr) := do
  if (← get).env.waits sc.prog e then sc.loadFirst e (← sc.hoistAll es) else pure es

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

/-- The place `p`, which a pointer keeps, its value in a hidden variable. -/
def BodyScope.keepPlace (sc : BodyScope) (p : Place) : LowerM Place := do pure (keptPlace (← sc.hoistPlace p))

/-- The arguments `es` of a call that gives a pointer: those with a parameter
in `made` in hidden variables, those before them evaluated now. -/
def BodyScope.keepValues (sc : BodyScope) : List (Option Param) → List Expr → LowerM (List Expr)
  | made :: rest, e :: es => do
    if made.isNone && rest.all Option.isNone then return e :: es
    let e ← match made, e with
      | some _, .place p => do pure (.place (← sc.keepPlace p))
      | some prm, e => do
        let h ← hiddenName
        sc.emit (.decl h (keptTy prm) (some e))
        pure (.place (.var h))
      | none, e => sc.hoist e
    pure (e :: (← sc.keepValues rest es))
  | _, es => pure es

/-- The call of `f` with the arguments `es`, evaluated now where a
conversion waits for them (`beforeConversions`). What is left of the call
is then in the order of the parameters (`inParamOrder`). -/
def BodyScope.lowerCall (sc : BodyScope) (f : Name) (es : List Expr) : LowerM Expr := do
  let (_, made) := (← get).env.pointedValues sc.prog (.call f es)
  if !made.isEmpty then return readingValue made (.call f (← sc.keepValues made es))
  if !(← get).env.waits sc.prog (.call f es) then return .call f es
  let (f, es) := inParamOrder f (← sc.hoistAll es)
  if f == tupleCall && (← get).env.mixedTuple sc.prog es then return .call f (← sc.loadTuple es)
  pure (.call f (← sc.loadFirst (.call f es) es))

end MojoGrimoire.Parse
