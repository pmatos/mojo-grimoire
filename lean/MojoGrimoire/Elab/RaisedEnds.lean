import MojoGrimoire.Core.Moves
import MojoGrimoire.Elab.Late
import MojoGrimoire.Elab.RaiseEdges

/-!
What dies as the last call that may raise returns (#1593).

A value that only the way out of a raising statement still needs is of no
use once nothing in the statement can raise any more. It dies there, right
after the last operation that may raise, and before the rest of the
statement: before the operands that are evaluated later, the temporaries,
the result that nothing uses, and the store. Where the last such operation
is not always evaluated, as in `a and f()`, the values die after the whole
operation when it was not (`tests/sweep/raised-ends/README.md`).

The old value that an assignment replaces is one of these values. It dies in
its variable's place among them when the target is a variable or a field, and
after all of them, at the store, when it is an element or is reached through
a reference.

The pass runs while the branches that stand for the ways out are still there
(`MojoGrimoire.Elab.edgeBlock`), since they tell what only a way out needs.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Where a statement stands: the slots and the types in scope, and the
variables, the last declared first. -/
structure Standing where
  prog : Program
  sl : Slots
  env : TyEnv
  order : List Name

/-- The places among `ds` that none of `used` meets. -/
def apartFrom (used ds : List Place) : List Place :=
  ds.filter fun d => !used.any (placeOverlaps d)

/-- Whether reading `e` needs nothing of the field `d`, although it may use other
parts of the variable that holds it. It says so only of operands that name what
they read. -/
def sparesField (st : Standing) (d : Place) (e : Expr) : Bool :=
  match e with
  | .place p | .copy p | .transfer p => spared p
  | .int _ | .num _ | .bool _ | .str _ => true
  | .withDrops e .. | .temp _ e => sparesField st d e
  | .method p _ es => spared p && es.attach.all fun ⟨e, _⟩ => sparesField st d e
  | .call _ es | .list _ es | .listInit _ es => es.attach.all fun ⟨e, _⟩ => sparesField st d e
  | _ => false
where
  spared (p : Place) : Bool :=
    p.isPath && (expandPlace st.prog st.sl st.env p).all fun o => !placeOverlaps d o.place

/-- The places among `ds` that evaluating the expressions `es` does not use. -/
def apartFromAll (st : Standing) (es : List Expr) (ds : List Place) : List Place :=
  ds.filter fun d => !(usesList st.sl es).any (placeOverlaps d) || d matches .field .. && es.all (sparesField st d)

/-- What reaching the place `p` and reading it uses. -/
def reachUses (st : Standing) (p : Place) : List Place := union (st.sl.of p) (indexUses st.sl p)

/-- The operation `e`, after which the places `ds` die before anything else is
done with its result, those that still hold a value. When `e` raises, they stay. What its result may point
into lives on, and so does what the pointers in it may point to. -/
def endAt (st : Standing) (ds : List Place) (e : Expr) : Expr :=
  match apartFrom (locSlots st.prog st.sl st.env e ++ pointedBy st.prog st.sl st.env e) ds with
  | [] => e
  | ds => if isGetter st.prog e then e else .withDrops (.withDrops e [] [] []) [] ds []

/-- The operands of the call `e` if it reads them by their turns
(`operandTurns`). -/
def turned? : Expr → Option (List Expr)
  | .call f args => if (operandTurns f).isEmpty then none else some args
  | _ => none

/-- The call `e`, which cannot raise itself but reads its operands `args` by
their turns (`turned?`), and one of them may raise. The places `ds` die once
they are all read, before the call runs, but for those that it reads where they
are: these die as it returns. -/
def endOnceRead (st : Standing) (ds : List Place) (args : List Expr) (e : Expr) : Expr :=
  let now := apartFromAll st args ds
  let late := ds.filter (!now.contains ·)
  endAt st late <| match now, e with
    | [], e => e
    | now, .withDrops w pre early post => .withDrops w (pre ++ now) early post
    | now, e => .withDrops e now [] []

/-- Whether a call of a function value of the type `t` may raise. -/
def valueRaises : Ty → Bool
  | t@(.fn ..) => t.callRaises
  | _ => true

/-- Whether `e` picks its value with `and` or `or`, where the right operand
may raise, so that the last operation that may is not always evaluated. -/
def skipsRaise (prog : Program) (op : BinOp) (b : Expr) : Bool :=
  (op == .and || op == .or) && exprRaises prog b

/-- Whether the operation at the top of `e` may raise, besides its operands. -/
def raisesAtOp (prog : Program) : Expr → Bool
  | .call f _ => callRaises prog f
  | .method _ m args => methodRaises prog m args
  | .callValue t .. => valueRaises t
  | .unary .. | .binary .. => operatorRaises prog || conditionRaises prog
  | _ => false

mutual
/-- The expression `e`, where the places `ds` die right after the last
operation that may raise. Those that a part evaluated beside it uses stay. -/
def endIn (st : Standing) (ds : List Place) (e : Expr) : Expr :=
  match e with
  | .call f args =>
    if callRaises st.prog f then endAt st ds e
    else if (turned? e).isSome then endOnceRead st ds args e
    else .call f (endInArgs st ds args)
  | .method p m args =>
    if methodRaises st.prog m args then endAt st ds e
    else if exprsRaise st.prog args then .method p m (endInArgs st (apartFrom (reachUses st p) ds) args)
    else .method (endInPlace st (apartFromAll st args ds) p) m args
  | .callValue t c args =>
    if !valueRaises t then .callValue t c (endInArgs st (apartFromAll st [c] ds) args)
    else endAt st ds e
  | .unary op a =>
    if operatorRaises st.prog || conditionRaises st.prog then endAt st ds e else .unary op (endIn st ds a)
  | .withDrops (.binary op a b) pre early post =>
    if raisesAtOp st.prog (.binary op a b) then endAt st ds e
    else if skipsRaise st.prog op b then
      let ds := apartFromAll st [a] ds
      endAt st (apartFromAll st [b] ds) (.withDrops (.binary op a (endIn st ds b)) pre early post)
    else if exprRaises st.prog b then
      .withDrops (.binary op a (endIn st (apartFromAll st [a] ds) b)) pre early post
    else .withDrops (.binary op (endIn st (apartFromAll st [b] ds) a) b) pre early post
  | .binary op a b =>
    if operatorRaises st.prog || conditionRaises st.prog then endAt st ds e
    else if skipsRaise st.prog op b then
      let ds := apartFromAll st [a] ds
      endAt st (apartFromAll st [b] ds) (.binary op a (endIn st ds b))
    else if exprRaises st.prog b then .binary op a (endIn st (apartFromAll st [a] ds) b)
    else .binary op (endIn st (apartFromAll st [b] ds) a) b
  | .withDrops w pre early post =>
    if raisesAtOp st.prog w then endAt st ds e
    else if let some args := turned? w then endOnceRead st ds args e
    else .withDrops (endIn st ds w) pre early post
  | .temp x e => .temp x (endIn st ds e)
  | .list t es => .list t (endInArgs st ds es)
  | .listInit t es => .listInit t (endInArgs st ds es)
  | .place p => .place (endInPlace st ds p)
  | .copy p => .copy (endInPlace st ds p)
  | .transfer p => .transfer (endInPlace st ds p)
  | e => e

/-- `endIn` in the last of the operands `es` that may raise. -/
def endInArgs (st : Standing) (ds : List Place) (es : List Expr) : List Expr :=
  match es with
  | [] => []
  | e :: es =>
    if exprsRaise st.prog es then e :: endInArgs st (apartFromAll st [e] ds) es
    else endIn st (apartFromAll st es ds) e :: es

/-- `endIn` in what reaching the place `p` evaluates. -/
def endInPlace (st : Standing) (ds : List Place) (p : Place) : Place :=
  match p with
  | .var x => .var x
  | .field p f => .field (endInPlace st ds p) f
  | .transferred p => .transferred (endInPlace st ds p)
  | .index p i =>
    if exprRaises st.prog i then .index p (endIn st (apartFrom (reachUses st p) ds) i)
    else .index (endInPlace st (apartFromAll st [i] ds) p) i
  | .deref x e => .deref x (endIn st ds e)
end

/-- Whether the operation at the top of `e` may raise and gives a value of its
own, which is there once everything else in `e` is done. -/
def raisesLast (st : Standing) : Expr → Bool
  | .withDrops e .. => raisesLast st e
  | .unary .. | .binary .. => false
  | e => raisesAtOp st.prog e && !isGetter st.prog e && (refCallee st.prog st.env e).all (·.1.origin.isNone)

/-- Whether the target `p` is a variable or a field of one, so that its old
value has its variable's place among those that die with it. -/
def ownTarget (st : Standing) (p : Place) : Bool :=
  !splitPlace.indexed p && (st.sl.aliases.lookup (rootOf p)).isNone

/-- The places `ds`, which are in the order in which they die, with `p`, whose
variable is as old as those declared before `ds` say. -/
def amongEnds (st : Standing) (p : Place) (ds : List Place) : List Place :=
  let at_ (q : Place) := st.order.idxOf (rootOf q)
  ds.filter (at_ · < at_ p) ++ p :: ds.filter (at_ p ≤ at_ ·)

/-- The operation `e` without the old value of `p` among the places that die
once it is done. -/
def keepingOld (p : Place) : Expr → Expr
  | .withDrops e pre early post => .withDrops e pre (early.filter (!placeOverlaps p ·)) post
  | e => e

/-- The value `e` of an assignment to `p` whose operation may raise and gives
the value itself. The places `ds` die once it is done, after its last uses and
before the store. When `p` is among them, its old value dies there alone. -/
def endBeforeStore (p : Place) (ds : List Place) (e : Expr) : Expr :=
  if ds.isEmpty then e else
    let old := ds.contains p
    match e with
    | .withDrops (.withDrops e [] [] []) pre [] [] =>
      .withDrops (.withDrops e [] [] []) (if old then pre.filter (!placeOverlaps p ·) else pre) ds []
    | e => .withDrops (.withDrops (if old then keepingOld p e else e) [] [] []) [] ds []

/-- The value `e` of an assignment without the old value of `p` among what dies
once its operation is done, or between that and the store. -/
def sparingOld (p : Place) : Expr → Expr
  | .withDrops (.withDrops e [] [] []) pre [] [] =>
    let pre := pre.filter (!placeOverlaps p ·)
    if pre.isEmpty then e else .withDrops (.withDrops e [] [] []) pre [] []
  | .withDrops e pre early post =>
    .withDrops e (pre.filter (!placeOverlaps p ·)) (early.filter (!placeOverlaps p ·)) (post.filter (!placeOverlaps p ·))
  | e => e

/-- Whether the old value of `p` is among the places `ds`, which die right after
the operation at the top of `e`, since that may raise, or has operands with
turns that may (`endIn`), and gives no reference to it. The assignment then
does not destroy it once more (`sparingOld`). -/
def endsOldAtTop (st : Standing) (p : Place) (ds : List Place) (e : Expr) : Bool :=
  topRaises e && ds.contains p && !(locSlots st.prog st.sl st.env e).any (placeOverlaps p)
where
  topRaises : Expr → Bool
    | .withDrops e .. => topRaises e
    | e => raisesAtOp st.prog e || (turned? e).isSome

/-- The statement `s`, where the places `ds` die right after the last
operation that may raise, and so does the value that it replaces if `old`. -/
def endStmt (st : Standing) (ds : List Place) (old : Bool) (s : Stmt) : Stmt :=
  match s with
  | .decl x t (some e) => if raisesLast st e then s else .decl x t (some (endIn st ds e))
  | .refDecl x e => .refDecl x (endIn st ds e)
  | .expr e => .expr (endIn st ds e)
  | .discard e => .discard (endIn st ds e)
  | .print es => .print (endInArgs st ds es)
  | .ret (some e) => .ret (some (endIn st ds e))
  | .assign p e =>
    if !exprRaises st.prog e then .assign (endInPlace st (apartFromAll st [e] ds) p) e else
      let own := ownTarget st p
      let ds := apartFrom (if own then [p] else reachUses st p) ds
      let ds := if own && old && (placeTyOf st.prog st.env p).any needsDrop then amongEnds st p ds else ds
      .assign p (if raisesLast st e then endBeforeStore p ds e
        else endIn st ds (if endsOldAtTop st p ds e then sparingOld p e else e))
  | s => s

/-- The branches of the way out that follows a statement, after the drops at
the start of `b`, if one does, with the places that those drops destroy. -/
def wayAfter : List Stmt → Option (List Place × List Stmt × List Stmt)
  | .drop p :: b => (wayAfter b).map fun (ds, w) => (p :: ds, w)
  | .dropIfPresent p :: b => (wayAfter b).map fun (ds, w) => (p :: ds, w)
  | .ifElse c yes no :: _ => if edgeOf c == some true then some ([], yes, no) else none
  | _ => none

/-- The places that only the way out that follows needs. -/
def onlyRaised (b : List Stmt) : List Place :=
  ((wayAfter b).map fun (_, _, no) => no.filterMap dropOf).getD []

/-- Whether the operation at the top of `s` is the one that may raise, and
values that it uses last die after the statement, at the start of `rest`. What
only the way out needs then dies after them, where it does already. -/
def endsArgsAfter (st : Standing) (s : Stmt) (rest : List Stmt) : Bool :=
  let ended := ((wayAfter rest).map (·.1)).getD []
  match s with
  | .expr e | .discard e | .assign _ e =>
    raisesLast st e && ended.any fun p => some p != filled s && (uses st.sl e).any (placeOverlaps p)
  | _ => false

/-- Whether the statement `s`, followed by `rest`, replaces a value that the way
out still needs: that of a part, which its variable holds, or that of a
variable which does not die where that way starts. -/
def replacesNeeded (s : Stmt) (rest : List Stmt) : Bool :=
  match s, wayAfter rest with
  | .assign (.var x) _, some (ended, yes, _) => !(ended ++ yes.filterMap dropOf).contains (.var x)
  | .assign .., some _ => true
  | _, _ => false

/-- The explicit block `b`, with its ways out, where the values that only the
way out of a statement needs die right after the last operation in it that
may raise. Those in `leaving` are what only the way out of a `return` that
follows needs. -/
def endBlock (st : Standing) (leaving : List Place) (b : List Stmt) : List Stmt :=
  match b with
  | [] => []
  | s :: rest =>
    let (sl, env) := scopeAfter st.prog st.sl st.env s
    let next := { st with sl, env, order := match s with | .decl x .. => x :: st.order | _ => st.order }
    match s with
    | .ifElse c yes no => match edgeOf c with
      | some after => .ifElse c yes no :: endBlock st (if after then [] else no.filterMap dropOf) rest
      | none =>
        let ds := (onlyRaised yes).filter (onlyRaised no).contains
        .ifElse (if ds.isEmpty || conditionRaises st.prog then c else endIn st ds c)
          (endBlock st [] yes) (endBlock st [] no) :: endBlock st [] rest
    | .whileLoop c body => .whileLoop c (endBlock st [] body) :: endBlock st [] rest
    | .ret e => endStmt st leaving false (.ret e) :: endBlock next [] rest
    | s =>
      let ds := onlyRaised rest
      let old := replacesNeeded s rest
      (if ds.isEmpty && !old || endsArgsAfter st s rest then s else endStmt st ds old s) ::
        endBlock next (if isDrop s then leaving else []) rest

/-- The explicit form that `place` gives the block `b`, found with the ways out
of each statement that may raise in it, if there is one. The body stands at
`st`. -/
def withEdges (st : Standing) (place : List Stmt → List Stmt) (b : List Stmt) : List Stmt :=
  if edgedBlock b || !blockRaises st.prog b then place b
  else settleBlock st.prog st.sl st.env (clearEdges (endBlock st [] (place (edgeBlock st.prog b))))

end MojoGrimoire.Elab
