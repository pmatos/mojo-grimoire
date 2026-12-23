import MojoGrimoire.Parse.PointerTemps
import MojoGrimoire.Parse.BindCalls
import MojoGrimoire.Parse.InferLine
import MojoGrimoire.Parse.Patterns
import MojoGrimoire.Parse.TargetNames

/-!
What a conditional expression does, as statements (#1753).

A conditional that is a reference to one of two places is a call
(`TyEnv.conditional`). Any other is a new value, which the statement that
holds it makes first, in a hidden variable: an `if` on the condition, whose
branches each initialize the variable from one arm. The statement then
takes the variable as it takes the result of a call. So
`take(mk(1) if c else x)` is read as `var h: T`, then an `if c` whose
branches are `var v = mk(1)` with `h = v^`, and `h = x`, and then
`take(h^)`.

An arm that is a place is given to the variable by the rule of
transfers: a variable at its last use moves, and any other place is copied.
An arm that is a value, or that converts, is made and then moved once. The
value of a `var`, of an assignment or of a `return` is made in the variable,
the place or the result itself, but for an arm that names the variable
assigned to, which is made elsewhere and then moved in.

The condition and the arm run in the first step of the order of operands,
in the order of the text. So what the statement evaluates before them, the
calls and the indices of the operands on their left, runs before the `if`,
each in a hidden variable of its own (`hoist`), while the places on their
left are read once the operation runs, as they always are. A conditional in
the right operand of `and` or `or` runs only when the left one lets it, and
one in the condition of a loop before each round.

The arguments of a call that converts one of them are evaluated in the same
way, before the first conversion (`TyEnv.waits`).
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
  let r := inferOwn sc.prog env exp e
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
  | .call "$listcomp" _ => true
  | .call f es => Expr.listSplits prog env es || env.waits prog (.call f es) || env.pointsToValue prog (.call f es)
  | .list _ es | .listInit _ es => Expr.listSplits prog env es
  | .method p m es => Place.splits prog env p || Expr.listSplits prog env es || env.waits prog (.method p m es) ||
      env.pointsToValue prog (.method p m es)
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
is then in the order of the parameters, whatever the order of the text
(`calleeTurns`). -/
def BodyScope.lowerCall (sc : BodyScope) (f : Name) (es : List Expr) : LowerM Expr := do
  let (_, made) := (← get).env.pointedValues sc.prog (.call f es)
  if !made.isEmpty then return readingValue made (.call f (← sc.keepValues made es))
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
  -- A pointer in an arm may point to less than the conditional.
  if isPointer t && u != some t then return ← put (.list t [e])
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

mutual
/-- The place `p`, with the values of the conditionals in it made. A member
of such a value is one of the hidden variable's, which does not change. -/
def BodyScope.lowerPlace (sc : BodyScope) : Place → LowerM Place
  | .var x => pure (.var x)
  | .field p f => do pure (.field (← sc.lowerPlace p) f)
  | .transferred p => do pure (.transferred (← sc.lowerPlace p))
  | .index p i => do
    let q ← sc.lowerPlace p
    if Expr.splits sc.prog (← get).env i then
      let q ← sc.hoistPlace q
      pure (.index q (← sc.lower .unknown i))
    else pure (.index q i)
  | .deref key e => do
    match ← sc.lower .unknown e with
    | .transfer (.var h) => pure (.transferred (.var h))
    | .place p => pure p
    | e => pure (.deref key e)
  termination_by p => sizeOf p

/-- The expression `e`, where the type `exp` is expected, with the value of
each conditional in it made before the statement that holds it. -/
def BodyScope.lower (sc : BodyScope) (exp : Ty) : Expr → LowerM Expr
  | .call "$if" [c, a, b] => do
    let env := (← get).env
    if (env.picked sc.prog a b).isSome then
      pure (.call condCall [← sc.lower .unknown c, a, b])
    else
    let known ← if !(Expr.names listCompCall a || Expr.names listCompCall b) then
        pure (sc.typeOf env exp (.call condCall [c, a, b]))
      else dryRun do
        let x ← sc.lower exp a
        let y ← sc.lower exp b
        pure (sc.typeOf (← get).env exp (.call condCall [.bool true, x, y]))
    match known with
      | some .noneType =>
        sc.choose (fun e => sc.emit (exprStmt e)) none .noneType c a b
        pure (.call noneCall [])
      | some t =>
        let h ← hiddenName
        sc.emit (.decl h t none)
        sc.choose (fun e => sc.emit (.assign (.var h) e)) none t c a b
        sc.heldValue h
      | none =>
        -- The errors inside the parts come first, and then that of the arms.
        sc.choose (fun e => sc.emit (.discard e)) none .noneType c a b
        sc.emit (.decl (← hiddenName) .noneType (some (.int 0)))
        pure (.call noneCall [])
  | .call "$listcomp" [e] => do
    let some t ← (if exp != .unknown then pure (some exp) else
        dryRun (sc.comprehend (fun e => do pure (sc.typeOf (← get).env .unknown e)) e) <&> (·.map Ty.list))
      | let _ ← sc.comprehend (fun e => do sc.emit (.decl (← hiddenName) .unknown (some e)); pure none) e
        pure (.call noneCall [])
    if !appends sc.prog t then sc.emit (.decl (← hiddenName) (indexErrorType (.missingMethod .unknown "append")) none)
    let h ← hiddenName
    sc.emit (.decl h t (emptyValue t))
    let _ ← sc.comprehend (fun e => do sc.emit (.expr (.method (.var h) "append" [e])); pure none) e
    sc.heldValue h
  | .call f es => do
    let es ← sc.lowerAll (if f == tupleCall then elementsOf sc.prog exp es.length else []) es
    sc.lowerCall f es
  | .list t es => do
    pure (.list t (← sc.lowerAll (elementsOf sc.prog (if t == .unknown then exp else t) es.length) es))
  | .listInit t es => do pure (.listInit t (← sc.lowerAll [] es))
  | .place p => do pure (.place (← sc.lowerPlace p))
  | .transfer p => do pure (.transfer (← sc.lowerPlace p))
  | .copy p => do pure (.copy (← sc.lowerPlace p))
  | .method p "$pointer" es => do
    let q ← sc.lowerPlace p
    let some e := (← get).env.madeValue? sc.prog q | return .method q pointerMaker es
    let h ← hiddenName
    sc.emit (.decl h .unknown (some e))
    pure (keptPointer h q)
  | .method p m es => do
    let q ← sc.lowerPlace p
    let q ← if Expr.listSplits sc.prog (← get).env es then sc.hoistPlace q else pure q
    let es ← sc.lowerAll [] es
    let (self, made) := (← get).env.pointedValues sc.prog (.method q m es)
    if self || !made.isEmpty then
      let q ← if self then sc.keepPlace q else sc.hoistPlace q
      return readingValue made (.method q m (← sc.keepValues made es))
    pure (.method q m (← sc.beforeConversions (.method q m es) es))
  | .callValue t c es => do
    let d ← sc.lower .unknown c
    let d ← if Expr.listSplits sc.prog (← get).env es then sc.hoist d else pure d
    pure (.callValue t d (← sc.lowerAll [] es))
  | .unary op a => do pure (.unary op (← sc.lower .unknown a))
  | .binary op a b => do
    let x ← sc.lower .unknown a
    if !Expr.splits sc.prog (← get).env b then return .binary op x b
    if op != .and && op != .or then
      let x ← sc.hoist x
      return .binary op x (← sc.lower .unknown b)
    let h ← hiddenName
    sc.emit (.decl h .unknown (some x))
    let right ← asBlock do
      let y ← sc.lower .unknown b
      sc.emit (.assign (.var h) y)
    let test := inferCond sc.prog (← get).env (.place (.var h))
    let (yes, no) := if op == .and then (right, []) else ([], right)
    modify fun st => { st with done := .ifElse test yes no :: st.done }
    sc.heldValue h
  | e => pure e
  termination_by e => sizeOf e

/-- Runs the condition `c`, and gives the arm that it chooses, `a` or `b`,
of the type `t`, to `put` (`giveArm`). -/
def BodyScope.choose (sc : BodyScope) (put : Expr → LowerM Unit) (target : Option Name) (t : Ty)
    (c a b : Expr) : LowerM Unit := do
  let c ← sc.lower .unknown c
  let test := inferCond sc.prog (← get).env c
  let yes ← asBlock do
    let e ← sc.lower (armExpected t a) a
    sc.giveArm put target t e
  let no ← asBlock do
    let e ← sc.lower (armExpected t b) b
    sc.giveArm put target t e
  modify fun st => { st with done := .ifElse test yes no :: st.done }
  termination_by sizeOf c + sizeOf a + sizeOf b + 1

/-- Runs the clauses `e` of a comprehension, the loops and the tests that they
stand for, with `put` on the element in the innermost one, and gives what
`put` gives (#1826). -/
def BodyScope.comprehend (sc : BodyScope) (put : Expr → LowerM (Option Ty)) : Expr → LowerM (Option Ty)
  | .call "$each" [e] => do
    -- The type expected of the comprehension gives none to an empty list in it.
    if e matches .list .unknown [] then sc.emit (.decl (← hiddenName) .unknown (some e))
    let e ← sc.lower .unknown e
    put (bindExpr sc.prog (← get).env e)
  | .call "$when" [c, e] => do
    let c ← sc.lower .unknown c
    let test := inferCond sc.prog (← get).env (bindExpr sc.prog (← get).env c)
    let outer ← get
    set { outer with done := [] }
    let r ← sc.comprehend put e
    let inner := (← get).done.reverse
    set { outer with done := .ifElse test inner [] :: outer.done }
    pure r
  | .call f [target, source, e] => do
    let b := (loopBinding? f).getD .plain
    let source ← sc.lower .unknown source
    let outer ← get
    let (source, t) := inferExpr sc.prog outer.env .unknown (bindExpr sc.prog outer.env source)
    let t := t.getD .unknown
    let (x, parts) := loopTarget b target (shadowName (unpackName ++ eachMark) outer.env.vars.length)
    let (x, b) := outer.env.loopTuple sc.prog x source t b (parts ++ [.expr e])
    let loop := outer.env.forLoop sc.prog x source t b
    let wrong := if isUnpacked x then loopMisfit sc.prog loop.inner x parts else []
    set { env := loop.inner, done := [] : Lowering }
    parts.zipIdx.forM fun (s, k) => sc.emitBefore s (parts.drop (k + 1) ++ [.expr e])
    let r ← sc.comprehend put e
    let inner := (← get).done.reverse
    set { env := loop.outer, done := .whileLoop loop.more (loop.next ++ wrong ++ inner) :: loop.setup.reverse ++ outer.done : Lowering }
    pure r
  | _ => pure none
  termination_by e => sizeOf e

/-- The operands `es`, where the types `exps` are expected of them in order,
with the values of the conditionals in them made. What an operand evaluates
before a conditional on its right is evaluated first. -/
def BodyScope.lowerAll (sc : BodyScope) (exps : List Ty) : List Expr → LowerM (List Expr)
  | [] => pure []
  | e :: es => do
    let x ← sc.lower (exps.headD .unknown) e
    let x ← if Expr.listSplits sc.prog (← get).env es then sc.hoist x else pure x
    pure (x :: (← sc.lowerAll exps.tail es))
  termination_by es => sizeOf es
end

end MojoGrimoire.Parse
