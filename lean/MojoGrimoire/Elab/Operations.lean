import MojoGrimoire.Elab.CopyDrops

/-!
The elaboration of the operations of an expression: the drops that each
call, method call, operator, list literal, `List[u](e)` and `.copy()`
makes, given the slots live once it is evaluated, and those of a subscript
that Mojo reads late (`MojoGrimoire.Elab.Late`) and of a literal operand,
which is built once its operation reads its operands but whose elements are
evaluated in turn. `MojoGrimoire.Elab.Elaborate` elaborates the statements
that hold them.

Elaboration returns, with each elaborated expression or place, the slots
that the input uses, those that it transfers in whole or in part, and
those that the elaboration destroys. An operation or a subscript reads
them from its operands instead of walking the operands again, so that a
right-nested chain of operators, such as `k + (k + …)`, is elaborated in time linear in its depth (#283), and so
is a chain of indices (#1118).
`MojoGrimoire.Elab.OperationFacts` proves that these are what walking the
input would give.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the expression is a place read. -/
def isPlace : Expr → Bool
  | .place _ => true
  | _ => false

theorem isPlace_iff {e : Expr} : isPlace e = true ↔ ∃ p, e = .place p := by
  cases e <;> simp [isPlace]

/-- The slots whose last use is the place read `e`, and that the elaborated
read `out` neither destroys nor moves away, in the order they die. A place
read is no operation, so it destroys nothing itself; in the index of a
place (`indexOwned`) these slots are released once the index is read,
before the place is read or assigned (#306, #377). -/
def indexEarly (ctx : Ctx) (e out : Expr) (keep : List Place) (indexOwned : Bool) : List Place :=
  if indexOwned && isPlace e then
    let inside := union (droppedIn out) (match out with | .place q => placeDrops q | _ => [])
    outerOnly (ctx.owned.filter fun s => (uses ctx.sl e).contains s && !keep.contains s &&
      !(transferredIn ctx e).contains s && !inside.contains s)
  else []

/-- `indexEarly` for an elaborated index, `i`, read from what its elaboration
returns instead of walking the index again; `bare` says whether the index is
a place read (`indexEarlyOf_eq`). -/
def indexEarlyOf (ctx : Ctx) (bare : Bool) (i : Elaborated Expr) (keep : List Place)
    (indexOwned : Bool) : List Place :=
  if indexOwned && bare then
    outerOnly (ctx.owned.filter fun s => i.uses.contains s && !keep.contains s &&
      !i.transferred.contains s && !i.dropped.contains s)
  else []

/-- The elaborated index `i` with the releases `early` of its own read, and
with `due` in a second, outer wrapper unless the setter loads it late
(`defer`). -/
def indexWrap (early : List Place) (i : Expr) (due : List Place) (defer : Bool) : Expr :=
  let out := withDropsOf i [] early []
  if defer then out
  else if early.isEmpty && !due.isEmpty then .withDrops (.withDrops out [] [] []) [] [] due else out

/-- The index expression of a place, given its elaboration `i`: the slots
whose last use it is are released once it is read (`indexEarly`). When the
integer setter loads the index late (`defer`) it releases `due` after the
store, so the index carries only the read's own releases; otherwise `due`
wraps the index in a second, outer wrapper. -/
def indexExpr (ctx : Ctx) (e : Expr) (keep : List Place) (b : Bool) (i : Expr) (due : List Place)
    (defer : Bool) : Expr :=
  let early := indexEarly ctx e i keep b
  let out := withDropsOf i [] early []
  if defer then out
  else if early.isEmpty && !due.isEmpty then .withDrops (.withDrops out [] [] []) [] [] due else out

mutual
/-- Elaborates the expression `e`, given the slots live once it is
evaluated, `after`: each operation in it destroys the values whose last use
it is, and a place is left as it is, for the operation or the statement
that uses it. At the top of a statement, `top`, an operation leaves what
dies once it is done to the statement, which destroys it with the
statement's other values. The right operand of `and` and `or` may not run:
it destroys what it uses once it is read when it runs, and the operation
when it does not, before what the left one last uses, which dies once it
is tested (#191). Later operands are elaborated first, since what they use
is live after the earlier ones. -/
def elabExpr (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) : Elaborated Expr :=
  match e with
  | .call f args =>
    let backs := backReads ctx args (callParams ctx.prog f)
    let d := opDrops ctx.owned
      (directArgs ctx args (callModes ctx.prog f) ++ mutHeld ctx args (callParams ctx.prog f))
      (union after (backUses backs))
    let gone := match callSig ctx.prog f with
      | .ok sig => transferredArgs ctx.sl false sig.params args
      | .error _ => []
    let pre := copiesFirst ctx e args (diff d.1 gone)
    let copies := copyDrops ctx e args pre
    let r := elabOps ctx args (union d.2.2 gone) [] copies (refFirst ctx e args (operandOrder f)) (backLive [] backs) after
      (calledArgs ctx.prog f args)
    .opAt ctx (top && !writesBack ctx.prog args (callParams ctx.prog f)) e (.call f r.out) r.uses
      (diff pre copies.flatten) (diff d.2.1 gone) r.dropped (union gone r.transferred)
  | .method p m args =>
    let ms := methodModes ctx.prog ctx.env p m args.length
    let prms := (methodSigOn ctx.prog ctx.env p m args.length).elim [] (·.params)
    let backs := backReads ctx args prms
    let d := opDrops ctx.owned (receiverOperand ctx p m ms.1 :: methodArgs ctx p m args ms.2)
      (union after (backUses backs))
    let margs := match (placeTyOf ctx.prog ctx.env p).bind fun t => (methodSig ctx.prog t m args.length).toOption with
      | some sig => transferredArgs ctx.sl false sig.params args
      | none => []
    let gone := union (consumedSlot ctx p m args.length)
      (union (consumedSlot ctx p m args.length true) margs)
    let pre := copiesFirst ctx e args (diff d.1 gone)
    let copies := copyDrops ctx e args pre
    let r := elabOps ctx args (union d.2.2 gone) [] copies (refFirst ctx e args .written) (backLive [] backs) after
    let q := (elabPlaceSum ctx p (union d.2.2 r.uses) false).1
    .opAt ctx (top && !writesBack ctx.prog args prms) e (.method q.out m r.out) (union (if receiverEvaluated p m then union (ctx.sl.received p m) q.uses else [])
        (if ctx.sl.looksWith p m then namedList ctx.sl args else r.uses))
      (diff pre copies.flatten) (diff d.2.1 gone) (q.dropped ++ r.dropped)
      (union gone (union q.transferred r.transferred))
  | .binary op a b =>
    -- An operand that never runs destroys nothing and keeps nothing alive.
    if shortCircuit op a then ⟨.binary op a b, [], droppedIn (.binary op a b), []⟩
    else if op == .and || op == .or then
      let a₀ := if isGetter ctx.prog a then locOperand ctx a true else directOf ctx a true
      let rb := elabExpr ctx false b (union (union after (opKeep ctx b)) (literalReads ctx a))
      let d := opDrops ctx.owned [a₀, (rb.uses, false)] after
      let rest := diff (diff d.2.1 rb.dropped) rb.transferred
      let b' := if rest.isEmpty then rb.out else .withDrops (.withDrops rb.out [] [] []) [] [] rest
      let ra := elabExpr ctx false a d.2.2
      .op (.binary op ra.out b') (union ra.uses rb.uses) d.1 [] d.2.1
        (ra.dropped ++ (rest ++ rb.dropped)) (union ra.transferred rb.transferred)
    else
      let byVal := fun e => ((refSlots ctx.prog ctx.sl ctx.env e).2.bind (seqCompare op)).isNone
      let d := opDrops ctx.owned (comparedArgs ctx [a, b] [byVal a, byVal b]) after
      let late := lateValue ctx.prog
      let held := union (if isGetter ctx.prog a then placeUses ctx [a] else [])
        (literalReads ctx a)
      let rb := if late b then elabLate ctx b (union d.2.2 (firstLoadUses ctx a b)) held
        else if wrapLiteral b then elabLate ctx b (union d.2.2 (firstLoadUses ctx a b)) held
        else elabExpr ctx false b (union d.2.2 held)
      let ra := if late a then
          elabLate ctx a (union d.2.2 (if getterFirst ctx a b then [] else lateUses ctx [b])) rb.uses
        else if wrapLiteral a then elabLate ctx a (union d.2.2 (secondLoadUses ctx a b)) rb.uses
        else elabExpr ctx false a (union d.2.2 rb.uses)
      .opAt ctx top e (.binary op ra.out rb.out) (union ra.uses rb.uses) d.1 d.2.1
        (ra.dropped ++ rb.dropped) (union ra.transferred rb.transferred)
  | .unary op a =>
    let d := opDrops ctx.owned (directArgs ctx [a] [true]) after
    let r := elabExpr ctx false a d.2.2
    .opAt ctx top e (.unary op r.out) r.uses d.1 d.2.1 r.dropped r.transferred
  | .list t es =>
    -- Built in its turn where it stands, an `Int` literal `[x]` is an
    -- operation of its own: what reading `x` last uses dies then, at the top
    -- of a statement after a reference that `x` returns is read (#1538).
    if t == .int && !ctx.standing then
      let r := elabOps ctx es (if top then union after (opKeep ctx e) else after) []
      ⟨.list t r.out, r.uses, r.dropped, r.transferred⟩
    else
    let d := opDrops ctx.owned (directArgs ctx (literalOrder ctx.prog (es.filter (!ctx.inTurn ·))) (elementModes t es)) after
    let gone := literalMoved ctx t es
    let pre := diff d.1 gone
    let elems := elementDrops ctx es pre
    let r := elabOps ctx es (union d.2.2 gone) [] elems
    .opAt ctx top e (.list t r.out) r.uses (diff pre elems.flatten) d.2.1 r.dropped r.transferred
  | .listInit u es =>
    let d := opDrops ctx.owned (directArgs ctx es []) after
    let r := elabOps ctx es d.2.2 []
    .opAt ctx top e (.listInit u r.out) r.uses d.1 d.2.1 r.dropped r.transferred
  | .copy p =>
    let d := opDrops ctx.owned [directOf ctx (.place p) false] after
    let q := (elabPlaceSum ctx p d.2.2 false).1
    .opAt ctx top e (.copy q.out) (union (ctx.sl.of p) q.uses) d.1 d.2.1 q.dropped
      q.transferred
  | .temp x v =>
    let r := elabExpr ctx false v after
    ⟨.temp x r.out, union (ctx.sl.named (.var x)) r.uses, r.dropped, r.transferred⟩
  | .place p =>
    let q := (elabPlaceSum ctx p after false).1
    ⟨.place q.out, union (ctx.sl.named p) q.uses, q.dropped, q.transferred⟩
  | .transfer p =>
    let q := (elabPlaceSum ctx p after false).1
    ⟨.transfer q.out, union (ctx.sl.named p) q.uses, q.dropped,
      union (union (transferSlots ctx.sl p false) (transferSlots ctx.sl p true)) q.transferred⟩
  | .callValue t c args =>
    let backs := backReads ctx args (valueParams t)
    let d := opDrops ctx.owned (directArgs ctx (c :: args) (valueModes ctx.prog t c))
      (union after (backUses backs))
    let gone := transferredArgs ctx.sl false (valueParams t) args
    let pre := copiesFirst ctx e args (diff d.1 gone)
    let copies := copyDrops ctx e args pre
    let r := elabOps ctx args (union d.2.2 gone) [] copies (refFirst ctx e args .written) (backLive [] backs) after
    let rc := elabExpr ctx false c (union (union d.2.2 gone) r.uses)
    .opAt ctx (top && !writesBack ctx.prog args (valueParams t)) e (.callValue t rc.out r.out) (union rc.uses r.uses) (diff pre copies.flatten)
      (diff d.2.1 gone) (rc.dropped ++ r.dropped) (union gone (union rc.transferred r.transferred))
  | .withDrops w pre early post => elabWrapped ctx w pre early post after [] []
  | e => ⟨e, uses ctx.sl e, droppedIn e, transferredIn ctx e⟩
termination_by structural e

/-- Elaborates the operands `es`, evaluated in order, given the slots live
once they are read, `after`, and those that the subscripts read late
before them use, `held`. Each is evaluated while those and what the
operands after it use live; a subscript read late that gives a value is
read later, while what those after it and the literals after it use lives
(`lateUses`), and what its reference points into (`getterKeeps`). A literal is built once
they are read, while what the later operands read then lives
(`argLoads`), but its elements are evaluated in turn (`elabLate`). Among
the elements of a literal that stands (`Ctx.inTurn`), a literal is built
in its turn instead, while what the later elements use lives. A subscript
assignment builds the literal assigned first, and operands that have turns
are read by them (`readAfter`, `assigned`, `OperandOrder.live`). A
subscript stored back once the call is done destroys what it last uses
then, given the slots live once it is: `callLive`, those live once the
call is, and its entry of `backs` (`backLive`, #1582). An operand marked
in `turns`, called in its turn (`calledArgs`), is evaluated then, as a
literal among the elements of one that stands is. -/
def elabOps (ctx : Ctx) (es : List Expr) (after held : List Place) (copies : List (List Place) := [])
    (order : OperandOrder := .written) (backs : List (Option (List Place)) := [])
    (callLive : List Place := []) (turns : List Bool := []) : Elaborated (List Expr) :=
  match es with
  | [] => ⟨[], [], [], []⟩
  | e :: rest =>
    let turn := ctx.inTurn e || turns.headD false
    let held' := if turn then held else if isGetter ctx.prog e then union held (placeUses ctx [e])
      else union held (literalReads ctx e)
    let last := if isGetter ctx.prog e then placeUses ctx [e] else literalReads ctx e
    let rs := elabOps ctx rest after held' copies.tail (order.past last) backs.tail callLive turns.tail
    let after := order.live after
    let due := copies.headD []
    let late := ctx.plain
    let next := (readAfter ctx.prog order rest).filter (!ctx.inTurn ·)
    let r := if assigned order e rest then elabExpr (ctx.valueOf e) false e (union after held)
      else if turn then elabExpr ctx false e (union (union after held) rs.uses)
      else if isGetter ctx.prog e then
        let live := union after (union (getterKeeps ctx e) (lateUses ctx next))
        (backs.headD none).elim (elabLate late e live (union held rs.uses) due) fun back =>
          elabLate late e (union callLive back) (union (union held rs.uses) live) due
      else if wrapLiteral e || !due.isEmpty then
        elabLate late e (union after (argLoads ctx next)) (union held rs.uses) due
      else elabExpr late false e (union (union after held) rs.uses)
    ⟨r.out :: rs.out, union (union r.uses (ctx.sl.passed e)) rs.uses, r.dropped ++ rs.dropped, union r.transferred rs.transferred⟩
termination_by structural es

/-- Elaborates the operand `e` read late, a subscript whose getter is
called or a literal that is built once every operand of its operation is
evaluated, given the slots live once it is read, `after`: the slots
`held`, which the operands read late before it and the operands after it
use, live while its arguments or elements are evaluated, in operand
order, since those operands are evaluated after them and read later. -/
def elabLate (ctx : Ctx) (e : Expr) (after held : List Place) (due : List Place := []) : Elaborated Expr :=
  match e with
  | .call f args =>
    let k := getterPlan ctx args (callModes ctx.prog f) after due
    let r := elabOps ctx args k.live held k.inner (turns := calledArgs ctx.prog f args)
    .opAt ctx false e (.call f r.out) r.uses k.pre k.post r.dropped r.transferred
  | .temp x v =>
    let r := elabLate ctx v after held due
    ⟨.temp x r.out, union (ctx.sl.named (.var x)) r.uses, r.dropped, r.transferred⟩
  | .list t es =>
    if t == .int then
      let r := elabOps ctx es after held (beforeFirst ctx.prog es due)
      ⟨.list t r.out, r.uses, r.dropped, r.transferred⟩
    else
    -- As a getter does, a literal releases a source that it reads with its
    -- own elements, and any other before them.
    let direct := directArgs ctx (literalOrder ctx.prog es) (es.map fun _ => true)
    let reads := literalReads ctx e ++ direct.flatMap (·.1)
    let early := diff due reads
    let live := diff after (due.filter reads.contains)
    let d := opDrops ctx.owned direct live
    let inner := beforeFirst ctx.prog es early
    let gone := literalMoved ctx t es
    let kept := diff d.1 gone
    let elems := elementDrops ctx es kept
    let r := elabOps ctx es (union d.2.2 gone) held (mergeDrops inner elems)
    let own := diff kept elems.flatten
    let pre := if inner.isEmpty then early ++ own else own
    .opAt ctx false e (.list t r.out) r.uses pre d.2.1 r.dropped r.transferred
  | .withDrops w pre early post => elabWrapped ctx w pre early post after held due
  | e => ⟨e, uses ctx.sl e, droppedIn e, transferredIn ctx e⟩
termination_by structural e

/-- Elaborates the operand `w` wrapped with drops, given the slots live
once it is read, `after`, and while it is evaluated, `held`, with the
releases `due` before it, as `elabLate` does. Only the element of an `Int`
read late (`markLate`) is wrapped before elaboration: its getter reads the
base and the index, which is evaluated as the getter's operand. -/
def elabWrapped (ctx : Ctx) (w : Expr) (pre early post after held due : List Place) : Elaborated Expr :=
  match w with
  | .place (.index q i) =>
    let k := elemPlan ctx q i after due
    let r := if isGetter ctx.prog i then elabLate ctx i (union k.live (getterKeeps ctx i)) held k.inner
      else elabExpr ctx false i (union k.live held)
    elemOut ctx q i after k (elabPlaceSum ctx q (union (union k.live held) r.uses) false).1 r
  | w => let e := .withDrops w pre early post; ⟨e, uses ctx.sl e, droppedIn e, transferredIn ctx e⟩
termination_by structural w

/-- Elaborates the indices of a place. A value whose last use is an index
dies there, before the index is read: a temporary origin dies after the
index loads it, and a slot whose last use the read of a bare place index
is, or of the reference it returns (`referents`), dies once it is read (`indexEarlyOf`). With `indexOwned`
the operation at the top of the index keeps those; a
place read releases them itself. An integer setter loads its final index
after its RHS (#127), so it receives the outstanding origins in the second
component and releases them after the store. The index is elaborated before
the place it indexes, which takes its uses from the result. -/
def elabPlaceSum (ctx : Ctx) (p : Place) (after : List Place) (defer : Bool) :
    Elaborated Place × List Place :=
  match p with
  | .var _ => (⟨p, [], [], []⟩, [])
  | .deref x e =>
    let r := elabExpr ctx false e (union after (ctx.sl.of p))
    (⟨.deref x r.out, r.uses, r.dropped, r.transferred⟩, [])
  | .field q f =>
    let base := (elabPlaceSum ctx q after false).1
    (⟨.field base.out f, base.uses, base.dropped, base.transferred⟩, [])
  | .transferred q =>
    let base := (elabPlaceSum ctx q after false).1
    (⟨.transferred base.out, base.uses, base.dropped, base.transferred⟩, [])
  | .index q e =>
    let keep := union after (ctx.sl.of q)
    let temps := (tempsIn e).reverse
    let owned := union ctx.owned temps
    let i := elabExpr { ctx with owned, indexOwned := true } true e keep
    let base := (elabPlaceSum ctx q (union keep i.uses) false).1
    let due := union (if defer then [] else referents ctx e (keep ++ i.dropped ++ i.transferred)) (diff (diff temps i.dropped) after)
    let early := indexEarlyOf ctx (isPlace e) i keep true
    let dropped := base.dropped ++ (i.dropped ++ early ++
      if !defer && early.isEmpty then due else [])
    (⟨.index base.out (indexWrap early i.out due defer),
      union base.uses (diff i.uses (tempsIn e)), dropped,
      union base.transferred i.transferred⟩, if defer then due else [])
termination_by structural p
end

/-- The place `p` with the releases of its indices made explicit, and the
origins that an integer setter releases after its store (`elabPlaceSum`). -/
def elabPlace (ctx : Ctx) (p : Place) (after : List Place) (defer : Bool) : Place × List Place :=
  ((elabPlaceSum ctx p after defer).1.out, (elabPlaceSum ctx p after defer).2)

/-- The elaborated place of a summary is the elaborated place. -/
theorem elabPlaceSum_out (ctx : Ctx) (p : Place) (after : List Place) (defer : Bool) :
    (elabPlaceSum ctx p after defer).1.out = (elabPlace ctx p after defer).1 := rfl

end MojoGrimoire.Elab
