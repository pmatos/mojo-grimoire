import MojoGrimoire.Parse.WriteBack
import MojoGrimoire.Parse.ComprehensionKinds
import MojoGrimoire.Parse.Gathered
import MojoGrimoire.Parse.OwnLoops
import MojoGrimoire.Parse.BindCalls
import MojoGrimoire.Parse.InferLine
import MojoGrimoire.Parse.Lowering
import MojoGrimoire.Parse.Patterns
import MojoGrimoire.Parse.TargetNames
import MojoGrimoire.Parse.TextLoops
import MojoGrimoire.Parse.ViewRoots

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

mutual
/-- The place `p`, with the values of the conditionals in it made. A member
of such a value is one of the hidden variable's, which does not change. -/
def BodyScope.lowerPlace (sc : BodyScope) : Place → LowerM Place
  | .var x => pure (.var x)
  | .field p f => do pure (.field (← sc.lowerPlace p) f)
  | .transferred p => do pure (.transferred (← sc.lowerPlace p))
  | .index p i => do
    let q ← sc.lowerPlace p
    let waits := (← get).env.indexFirst sc.prog q i || (← get).env.indicesWait sc.prog q i
    if Expr.splits sc.prog (← get).env i || waits then
      let q ← sc.hoistPlace q
      let i ← sc.lower .unknown i
      pure (.index q (← if waits then sc.hoist i else pure i))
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
    else if let some (x, y) := env.pickedAfter sc.prog a b then
      let test := inferCond sc.prog env (← sc.lower .unknown c)
      let h ← hiddenName
      sc.emit (.decl h .bool none)
      let yes ← asBlock do sc.emit (.assign (.var h) (.bool true)); let _ ← sc.lower .unknown a
      let no ← asBlock do sc.emit (.assign (.var h) (.bool false)); let _ ← sc.lower .unknown b
      modify fun st => { st with done := .ifElse test yes no :: st.done }
      pure (.call condCall [← sc.heldValue h, x, y])
    else if let some (x, y) := env.viewArms? sc.prog a b then
      sc.chooseView (inferCond sc.prog env (← sc.lower .unknown c)) x y
    else
    let known ← if !(Expr.names compCall a || Expr.names compCall b) then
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
        sc.choose (fun e => sc.emit (discardedArm (inferExpr sc.prog env .unknown) a b e)) none .noneType c a b
        sc.emit (misfitArms (← hiddenName) ([a, b].map (inferExpr sc.prog env .unknown)))
        pure (.call noneCall [])
  | .call "$chain" (.binary op a b :: links) => sc.lowerChain (.binary op) a b links
  | .call "$chain" (.call f [a, b] :: links) => sc.lowerChain (fun x y => .call f [x, y]) a b links
  | .call "$assign" [.place p, e@(.call "$if" [c, a, b])] => do
    -- The value of a conditional is made in the place that it is assigned to.
    let p ← sc.hoistPlace (← sc.lowerPlace p)
    let env := (← get).env
    let exp := (sc.typeOf env .unknown (.place p)).getD .unknown
    if (env.lookup (splitPlace p).1).isNone then return .place p
    let made := if storesDirectly sc.prog env p && !registerValue sc.prog exp && (valueConditional? sc.prog env e).isSome then
        sc.typeInPlace? env exp e
      else none
    match made with
    | some u =>
      sc.choose (fun e => sc.emit (.assign p e)) (some (splitPlace p).1) u c a b
      pure (.place p)
    | none => sc.assignTo p exp (← sc.lower exp e)
  | .call "$assign" [.place p, e] => do
    let p ← sc.hoistPlace (← sc.lowerPlace p)
    let env := (← get).env
    let exp := (sc.typeOf env .unknown (.place p)).getD .unknown
    -- An assignment here declares no variable.
    if (env.lookup (splitPlace p).1).isNone then return .place p
    sc.assignTo p exp (← sc.lower exp e)
  | .call "$assign" [a, e] => do
    let p ← sc.save (← sc.lower .unknown a)
    let p := match p with
      | .place p | .transfer p => p
      | _ => .var condMark
    sc.emit (.assign (.transferred p) (← sc.lower .unknown e))
    pure (.place p)
  | .call "$turned" [.method p m es, .list _ places] => do
    -- The receiver comes before the arguments, which run in the order of the text.
    let q ← sc.hoistPlace (← sc.lowerPlace p)
    pure (.method q m (← sc.hoistTurned places (← sc.lowerAll [] es)))
  | .call "$turned" [.call f es, .list _ places] => do
    sc.lowerCall f (← sc.hoistTurned places (← sc.lowerAll [] es))
  | .call "$comp" [e] => do
    let m := compMethod e
    let (exp, after) := bareComprehension sc.prog exp m
    let some t ← (if exp != .unknown then pure (some exp) else
        dryRun (sc.comprehend (fun es => do pure (compType? sc.prog (sc.typeOf (← get).env .unknown) m es)) e))
      | let _ ← sc.comprehend (fun es => do
          es.forM fun e => do sc.emit (.decl (← hiddenName) .unknown (some e))
          -- A key that no dictionary can have.
          sc.emit (.decl (← hiddenName) .noneType (some (.int 0)))
          pure none) e
        pure (.call noneCall [])
    if !fills sc.prog t m (if m == "__setitem__" then 2 else 1) then
      sc.emit (.decl (← hiddenName) (indexErrorType (.missingMethod .unknown m)) none)
    let h ← hiddenName
    let env := (← get).env
    if let some start := if t == .list textSpan then env.noViews sc.prog e else none then
      sc.emit (.refDecl h start)
      let _ ← sc.comprehend (fun es => do
        sc.emit (.expr (.call (stringCallee GatherOp.put.method) (.place (.var h) :: es))); pure none) e
      return .call (stringCallee GatherOp.made.method) [.place (.var h)]
    sc.emit (.decl h t (emptyValue t))
    let _ ← sc.comprehend (fun es => do sc.emit (.expr (.method (.var h) m es)); pure none) e
    after.forM sc.emit
    sc.heldValue h
  | .call "List" [e] => do
    let e ← sc.lower .unknown e
    if (← get).env.gathers sc.prog .unknown e then sc.gather e else sc.lowerCall "List" [e]
  | .call "$static" [.place p, e] => do
    sc.findReceiver false p
    sc.lower exp e
  | .call f es => do
    let ts := if f == tupleCall then elementsOf sc.prog exp es.length else []
    let es ← sc.lowerAll ts es
    if f == tupleCall then return ← sc.lowerCall f (← sc.elementTurns ts es)
    if (← get).env.writesPart sc.prog (.call f es) then
      let (f, es) := inParamOrder f (← sc.hoistAll es)
      sc.callChanging (.call f es)
    else sc.lowerCall f es
  | .list t es => do
    let exp := if t == .unknown then exp else t
    let ts := elementsOf sc.prog exp es.length
    let es ← sc.lowerAll ts es
    if exp != .unknown && (← get).env.mixedElems sc.prog es then return .list t (← sc.elementsRead es)
    pure (.list t (← sc.elementTurns ts (← sc.beforeGetters es)))
  | .listInit t es => do
    let es ← sc.lowerAll [] es
    match es.filter ((← get).env.gathers sc.prog t) with
    | [e] => sc.gather e
    | _ => pure (.listInit t (← sc.beforeGetters es))
  | .place p => do pure (.place (← sc.lowerPlace p))
  | .transfer p => do pure (.transfer (← sc.lowerPlace p))
  | .copy p => do pure (.copy (← sc.lowerPlace p))
  | .method p "$pointer" es => do
    let q ← sc.lowerPlace p
    if !(← get).env.madePlace sc.prog q then return .method q pointerMaker es
    pure (keptPointer (← sc.keepPlace q))
  | .method p m es => do
    if (← get).env.findsForStatic sc.prog p m es then
      have := sizeOf_args_pos es
      sc.findReceiver false p
      let es ← sc.lowerAll [] es
      return staticFound (bindMethod sc.prog (← get).env p m es)
    let q ← sc.lowerPlace p
    let env := (← get).env
    if sc.prog.structs.any (·.statics.contains m) && (bindMethod sc.prog env q m es) matches .call .. then
      sc.find q
      let es ← sc.lowerAll [] es
      return staticFound (bindMethod sc.prog (← get).env q m es)
    if env.writesPart sc.prog (.method q m es) then
      let q ← sc.hoistPlace q
      return ← sc.callChanging (.method q m (← sc.hoistAll (← sc.lowerAll [] es)))
    let q ← if Expr.listSplits sc.prog env es || env.gettersWait sc.prog (.place q :: es) then
      sc.hoistPlace q else pure q
    let es ← sc.lowerAll [] es
    let (self, made) := (← get).env.pointedValues sc.prog (.method q m es)
    if self || !made.isEmpty then return ← sc.keepMethod self made q m es
    pure (.method q m (← sc.beforeConversions (.method q m es) es))
  | .callValue t c es => do
    let d ← sc.lower .unknown c
    let d ← if Expr.listSplits sc.prog (← get).env es then sc.hoist d else pure d
    pure (.callValue t d (← sc.lowerAll [] es))
  | .unary op a => do pure (.unary op (← sc.lower .unknown a))
  | .binary op a b => do
    let x ← sc.lower .unknown a
    if op != .and && op != .or then
      if (← get).env.gettersWait sc.prog [x, b] then
        let x ← sc.hoist x
        return .binary op x (← sc.hoist (← sc.lower .unknown b))
      if !Expr.splits sc.prog (← get).env b then return ← sc.lowerOperands op x b
      let x ← sc.hoist x
      return ← sc.lowerOperands op x (← sc.lower .unknown b)
    if !Expr.splits sc.prog (← get).env b then return .binary op x b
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

/-- Runs what finding the receiver `p` of a static method runs
(`BodyScope.find`), and reads `p` when `read` holds. -/
def BodyScope.findReceiver (sc : BodyScope) (read : Bool) : Place → LowerM Unit
  | .deref _ (.call "$if" [c, a, b]) => sc.findChosen read c a b
  | p => do
    if !foundFreely p then sc.find (← sc.lowerPlace p)
    else if read then sc.emit (.discard (.place p))
  termination_by p => sizeOf p + 1

/-- Runs what finding the conditional receiver `a if c else b` runs: the
condition, and the arm that it chooses, whose value is made as that of any
conditional. An arm that is a place is read, unless both are found freely or
`read` holds. -/
def BodyScope.findChosen (sc : BodyScope) (read : Bool) (c a b : Expr) : LowerM Unit := do
  let read := read || !match a, b with
    | .place p, .place q => foundFreely p && foundFreely q
    | _, _ => false
  let value := ((← get).env.picked sc.prog a b).isNone
  let c ← sc.lower .unknown c
  let test := inferCond sc.prog (← get).env c
  let yes ← asBlock (sc.findArm read (value && !(b matches .place _)) a)
  let no ← asBlock (sc.findArm read (value && !(a matches .place _)) b)
  modify fun st => { st with done := .ifElse test yes no :: st.done }
  termination_by sizeOf c + sizeOf a + sizeOf b + 2

/-- Runs what the arm `e` of a conditional receiver runs (`findChosen`). A
transfer is a place unless the other arm is a value, `owned`. -/
def BodyScope.findArm (sc : BodyScope) (read owned : Bool) (e : Expr) : LowerM Unit := do
  let env := (← get).env
  match _h : e with
  | .place p =>
    let (e', _) := inferExpr sc.prog env .unknown (.place p)
    if e' matches .place _ || env.refResult sc.prog e' then return ← sc.findReceiver read p
  | .transfer p => if !owned then return ← sc.findReceiver read p
  | .call "$if" [c, a, b] => if (env.picked sc.prog a b).isSome then return ← sc.findChosen read c a b
  | _ => pure ()
  let e' ← sc.lower .unknown e
  let t := (sc.typeOf (← get).env .unknown e').getD .unknown
  sc.giveArm (fun e => do sc.emit (.decl (← hiddenName) t (some e))) none t e'
  termination_by sizeOf e + 1

/-- The value of the chain that first compares `a` and `b` by `compare`, and
then runs its other comparisons, `links` (`chainCall`), as long as each one
before is true. One of literals alone has its value at once. -/
def BodyScope.lowerChain (sc : BodyScope) (compare : Expr → Expr → Expr) (a b : Expr) (links : List Expr) :
    LowerM Expr := do
  if let some v := sc.literalChain? (← get).env (compare a b) b links then return .bool v
  let x ← sc.hoist (← sc.lower .unknown a)
  let (first, last) ← sc.twoUses true (compare x) (← sc.lower .unknown b)
  let h ← hiddenName
  sc.emit (.decl h .unknown (some (compare x first)))
  let middle ← sc.keepSecond last
  let env := (← get).env
  let t := (env.lookup h).getD .unknown
  let raises := match (inferExpr sc.prog env .unknown (compare x first)).1 with
    | .call f _ => (findCallee sc.prog f).any (·.raises)
    | _ => false
  let same ← sc.lowerLinks h t middle links
  if same && !raises && (t == .unknown || registerValue sc.prog t) then sc.heldValue h
  else pure (.call chainMisfit [])
  termination_by sizeOf a + sizeOf b + sizeOf links + 1

/-- Runs the comparisons `links` of a chain, whose result so far the hidden
variable `h` of the type `t` holds and whose last operand is `middle`, while
`h` is true. Gives whether each has the type `t`. -/
def BodyScope.lowerLinks (sc : BodyScope) (h : Name) (t : Ty) (middle : Expr) : List Expr → LowerM Bool
  | .binary op _ b :: links => sc.lowerLink h t (.binary op) middle b links
  | .call f [_, b] :: links => sc.lowerLink h t (fun x y => .call f [x, y]) middle b links
  | _ => pure true
  termination_by links => sizeOf links

/-- Runs the comparison `compare` of `middle` and `b`, and then those of
`links` (`lowerLinks`). -/
def BodyScope.lowerLink (sc : BodyScope) (h : Name) (t : Ty) (compare : Expr → Expr → Expr) (middle b : Expr)
    (links : List Expr) : LowerM Bool := do
  let outer ← get
  let test := inferCond sc.prog outer.env (.place (.var h))
  set { outer with done := [] }
  let y ← sc.lower .unknown b
  let (first, last) ← if links.isEmpty then pure (y, y) else sc.twoUses false (compare middle) y
  let e := compare middle first
  let same := (sc.typeOf (← get).env .unknown e).all (· == t)
  sc.emit (if same then .assign (.var h) e else .discard e)
  let others ← sc.lowerLinks h t last links
  set { outer with done := .ifElse test (← get).done.reverse [] :: outer.done }
  pure (same && others)
  termination_by sizeOf b + sizeOf links + 1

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
stand for, with `put` on the element, or on the key and the value, in the innermost
one, and gives what `put` gives (#1826). -/
def BodyScope.comprehend (sc : BodyScope) (put : List Expr → LowerM (Option Ty)) : Expr → LowerM (Option Ty)
  | .call "$each" es | .call "$member" es | .call "$pair" es => do
    -- The type expected of the comprehension gives none to an empty list in it.
    if let some e := es.find? (· matches .list .unknown []) then sc.emit (.decl (← hiddenName) .unknown (some e))
    let es ← sc.lowerAll [] es
    let env := (← get).env
    put (es.map (bindExpr sc.prog env))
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
    let source := bindExpr sc.prog outer.env source
    let (x, parts) := loopTarget b target (shadowName (unpackName ++ eachMark) outer.env.vars.length)
    let loop := (outer.env.dictLoop? sc.prog (inferExpr sc.prog outer.env .unknown) x source b).getD <|
      (outer.env.loopOver sc.prog x source b (parts ++ [.expr e])).2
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
    let t := exps.headD .unknown
    let x ← if !Expr.listSplits sc.prog (← get).env es then pure x
      else if t == .unknown then sc.hoist x else sc.hoistMade t x
    pure (x :: (← sc.lowerAll exps.tail es))
  termination_by es => sizeOf es
end

end MojoGrimoire.Parse
