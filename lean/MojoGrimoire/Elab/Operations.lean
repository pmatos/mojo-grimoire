import MojoGrimoire.Check.Ownership
import MojoGrimoire.Elab.Operands

/-!
The elaboration of the operations of an expression: the drops that each
call, method call, operator, list literal, `List[u](e)` and `.copy()`
makes, given the slots live once it is evaluated, and those of a subscript
that Mojo reads late (`MojoGrimoire.Elab.Late`) and of a literal operand,
which is built once its operation reads its operands but whose elements are
evaluated in turn. `MojoGrimoire.Elab.Elaborate` elaborates the statements
that hold them.

Elaboration returns, with each elaborated expression, the slots that the
expression uses, those that it transfers in whole or in part, and those
that the elaboration destroys. An operation reads
them from its operands instead of walking the operands again, so that a
right-nested chain of operators, such as `a and (b or (a and …))` or
`k + (k + …)`, is elaborated in time linear in its depth (#283).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- The slots that the elaborated expression `e` destroys. -/
def droppedIn : Expr → List Place
  | .withDrops e pre early post => pre ++ early ++ post ++ droppedIn e
  | .call _ args | .list _ args | .listInit _ args => droppedList args
  | .method p _ args => placeDrops p ++ droppedList args
  | .binary _ a b => droppedIn a ++ droppedIn b
  | .unary _ a | .temp _ a => droppedIn a
  | .place p | .transfer p | .copy p => placeDrops p
  | .callValue _ c args => droppedIn c ++ droppedList args
  | _ => []

/-- The slots that the elaborated expressions `es` destroy. -/
def droppedList : List Expr → List Place
  | [] => []
  | e :: es => droppedIn e ++ droppedList es
end

/-- An elaboration, `out`, of an expression or of a list of operands, with
the slots that the input uses, `uses`, and those that `out` destroys,
`dropped`: `elabExpr_uses` and `elabExpr_dropped` show that they are
`uses` and `droppedIn`. `transferred` holds each slot from which the input may
transfer a whole value or a part, including a consuming method receiver. -/
structure Elaborated (α : Type) where
  out : α
  uses : List Place
  dropped : List Place
  transferred : List Place

/-- The elaborated operation `e`, which uses `u`, destroys `pre` once its
operands are read and `early` then `post` once it is done, and whose
operands destroy `inner`. The inputs may transfer from `moved`. -/
def Elaborated.op (e : Expr) (u pre early post inner moved : List Place) : Elaborated Expr :=
  ⟨withDropsOf e pre early post, u, pre ++ early ++ post ++ inner, moved⟩

/-- The elaborated operation `e`, made from `src`, which uses `u`, destroys
`pre` once its operands are read and `post` once it is done, and whose
operands destroy `inner`. The parameters among `post` die before the
temporaries that a call borrows, even at the top of a statement, `top`;
the local variables die after them, or with the statement's other values
at its top (`splitPost`, #407), but the hidden variables of the
temporaries made in its operands, which die with the temporaries that a
call borrows (#199). So do, at the top, the parameters that a reference it
returns may point into, which the statement reads once the operation is
done: the statement destroys them after its other values (#422). In a
place's index (`indexOwned`) the local variables die once the index is read
instead, before the place. -/
def Elaborated.opAt (ctx : Ctx) (top : Bool) (src e : Expr) (u pre post inner moved : List Place) :
    Elaborated Expr :=
  let s := splitPost ctx (if top then diff post (locSlots ctx.prog ctx.sl ctx.env src) else post)
  .op e u pre s.1 (if top then s.2.filter fun q =>
    (tempsIn e).contains q || (ctx.indexOwned && ctx.owned.contains q) else s.2) inner moved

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

/-- The index expression of a place, given its elaboration `i`: the slots
whose last use it is are released once it is read (`indexEarly`). When the
integer setter loads the index late (`defer`) it releases `due` after the
store, so the index carries only the read's own releases; otherwise `due`
wraps the index in a second, outer wrapper. -/
def indexExpr (ctx : Ctx) (e : Expr) (keep : List Place) (b : Bool) (i : Expr) (due : List Place)
    (defer : Bool) : Expr :=
  let early := indexEarly ctx e i keep b
  let out := withDropsOf i early [] []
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
    let d := opDrops ctx.owned (directArgs ctx args (callModes ctx.prog f)) after
    let gone := match callSig ctx.prog f with
      | .ok sig => transferredArgs ctx.sl false sig.params args
      | .error _ => []
    let r := elabOps ctx args (union d.2.2 gone) []
    .opAt ctx top e (.call f r.out) r.uses (diff d.1 gone) (diff d.2.1 gone) r.dropped
      (union gone r.transferred)
  | .method p m args =>
    let ms := methodModes ctx.prog ctx.env p m args.length
    let d := opDrops ctx.owned (directOf ctx (.place p) ms.1 :: directArgs ctx args ms.2)
      after
    let margs := match (placeTyOf ctx.prog ctx.env p).bind fun t => (methodSig ctx.prog t m args.length).toOption with
      | some sig => transferredArgs ctx.sl false sig.params args
      | none => []
    let gone := union (consumedSlot ctx p m args.length)
      (union (consumedSlot ctx p m args.length true) margs)
    let r := elabOps ctx args (union d.2.2 gone) []
    let q := (elabPlace ctx p (union d.2.2 r.uses) false).1
    .opAt ctx top e (.method q m r.out) (union (uses ctx.sl (.place p)) r.uses) (diff d.1 gone)
      (diff d.2.1 gone) (placeDrops q ++ r.dropped)
      (union gone (union (transferredIn ctx (.place p)) r.transferred))
  | .binary op a b =>
    if op == .and || op == .or then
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
      let d := opDrops ctx.owned (directArgs ctx [a, b] [byVal a, byVal b]) after
      let late := lateValue ctx.prog
      let held := union (if isGetter ctx.prog a then placeUses ctx [a] else [])
        (literalReads ctx a)
      let rb := if late b then elabLate ctx b d.2.2 held else elabExpr ctx false b (union d.2.2 held)
      let ra := if late a then
          elabLate ctx a (union d.2.2 (placeUses ctx ([b].filter (isGetter ctx.prog)))) rb.uses
        else elabExpr ctx false a (union d.2.2 rb.uses)
      .opAt ctx top e (.binary op ra.out rb.out) (union ra.uses rb.uses) d.1 d.2.1
        (ra.dropped ++ rb.dropped) (union ra.transferred rb.transferred)
  | .unary op a =>
    let d := opDrops ctx.owned (directArgs ctx [a] [true]) after
    let r := elabExpr ctx false a d.2.2
    .opAt ctx top e (.unary op r.out) r.uses d.1 d.2.1 r.dropped r.transferred
  | .list t es =>
    if t == .int then
      let r := elabOps ctx es after []
      ⟨.list t r.out, r.uses, r.dropped, r.transferred⟩
    else
    let d := opDrops ctx.owned (directArgs ctx es (es.map fun _ => true)) after
    let r := elabOps ctx es d.2.2 []
    .opAt ctx top e (.list t r.out) r.uses d.1 d.2.1 r.dropped r.transferred
  | .listInit u es =>
    let d := opDrops ctx.owned (directArgs ctx es []) after
    let r := elabOps ctx es d.2.2 []
    .opAt ctx top e (.listInit u r.out) r.uses d.1 d.2.1 r.dropped r.transferred
  | .copy p =>
    let d := opDrops ctx.owned [directOf ctx (.place p) false] after
    let q := (elabPlace ctx p d.2.2 false).1
    .opAt ctx top e (.copy q) (uses ctx.sl (.copy p)) d.1 d.2.1 (placeDrops q)
      (transferredIn ctx (.copy p))
  | .temp x v =>
    let r := elabExpr ctx false v after
    ⟨.temp x r.out, union (ctx.sl.of (.var x)) r.uses, r.dropped, r.transferred⟩
  | .place p =>
    let q := (elabPlace ctx p after false).1
    ⟨.place q, uses ctx.sl e, droppedIn (.place q), transferredIn ctx e⟩
  | .transfer p =>
    let q := (elabPlace ctx p after false).1
    ⟨.transfer q, uses ctx.sl e, droppedIn (.transfer q), transferredIn ctx e⟩
  | .callValue t c args =>
    let d := opDrops ctx.owned (directArgs ctx (c :: args) (valueModes ctx.prog t)) after
    let gone := transferredArgs ctx.sl false (valueParams t) args
    let r := elabOps ctx args (union d.2.2 gone) []
    let rc := elabExpr ctx false c (union (union d.2.2 gone) r.uses)
    .opAt ctx top e (.callValue t rc.out r.out) (union rc.uses r.uses) (diff d.1 gone)
      (diff d.2.1 gone) (rc.dropped ++ r.dropped) (union gone (union rc.transferred r.transferred))
  | e => ⟨e, uses ctx.sl e, droppedIn e, transferredIn ctx e⟩
termination_by structural e

/-- Elaborates the operands `es`, evaluated in order, given the slots live
once they are read, `after`, and those that the subscripts read late
before them use, `held`. Each is evaluated while those and what the
operands after it use live; a subscript read late that gives a value is
read later, while what those after it use lives. A literal is built once
they are read, while what the later operands read then lives
(`argLoads`), but its elements are evaluated in turn (`elabLate`). -/
def elabOps (ctx : Ctx) (es : List Expr) (after held : List Place) : Elaborated (List Expr) :=
  match es with
  | [] => ⟨[], [], [], []⟩
  | e :: rest =>
    let held' := if isGetter ctx.prog e then union held (placeUses ctx [e])
      else union held (literalReads ctx e)
    let rs := elabOps ctx rest after held'
    let r := if lateValue ctx.prog e then
        elabLate ctx e (union after (placeUses ctx (rest.filter (isGetter ctx.prog))))
          (union held rs.uses)
      else if wrapLiteral e then
        elabLate ctx e (union after (argLoads ctx rest)) (union held rs.uses)
      else elabExpr ctx false e (union (union after held) rs.uses)
    ⟨r.out :: rs.out, union r.uses rs.uses, r.dropped ++ rs.dropped, union r.transferred rs.transferred⟩
termination_by structural es

/-- Elaborates the operand `e` read late, a subscript whose getter is
called or a literal that is built once every operand of its operation is
evaluated, given the slots live once it is read, `after`: the slots
`held`, which the operands read late before it and the operands after it
use, live while its arguments or elements are evaluated, in operand
order, since those operands are evaluated after them and read later. -/
def elabLate (ctx : Ctx) (e : Expr) (after held : List Place) : Elaborated Expr :=
  match e with
  | .call f args =>
    let d := opDrops ctx.owned (directArgs ctx args (callModes ctx.prog f)) after
    let r := elabOps ctx args d.2.2 held
    .opAt ctx false e (.call f r.out) r.uses d.1 d.2.1 r.dropped r.transferred
  | .list t es =>
    if t == .int then
      let r := elabOps ctx es after held
      ⟨.list t r.out, r.uses, r.dropped, r.transferred⟩
    else
    let d := opDrops ctx.owned (directArgs ctx es (es.map fun _ => true)) after
    let r := elabOps ctx es d.2.2 held
    .opAt ctx false e (.list t r.out) r.uses d.1 d.2.1 r.dropped r.transferred
  | e => ⟨e, uses ctx.sl e, droppedIn e, transferredIn ctx e⟩
termination_by structural e

/-- Elaborates the indices of a place. A value whose last use is an index
dies there, before the index is read: a temporary origin dies after the
index loads it, and a slot whose last use the read of a bare place index
is dies once it is read (`indexEarly`). The context's `indexOwned` holds
so that the operation at the top of the index keeps those releases; a
place read releases them itself. An integer setter loads its final index
after its RHS (#127), so it receives the outstanding origins in the second
component and releases them after the store. -/
def elabPlace (ctx : Ctx) (p : Place) (after : List Place) (defer : Bool) : Place × List Place :=
  match p with
  | .var _ => (p, [])
  | .field q f => (.field (elabPlace ctx q after false).1 f, [])
  | .transferred q => (.transferred (elabPlace ctx q after false).1, [])
  | .index q e =>
    let keep := union after (ctx.sl.of q)
    let base := (elabPlace ctx q (union keep (uses ctx.sl e)) false).1
    let temps := (tempsIn e).reverse
    let owned := union ctx.owned temps
    let i := elabExpr { ctx with owned, indexOwned := true } true e keep
    let due := diff temps i.dropped
    let out := indexExpr ctx e keep true i.out due defer
    if defer then (.index base out, due)
    else (.index base out, [])
termination_by structural p
end

/-- An operation's drops come before those of its operands. -/
theorem droppedIn_withDropsOf (e : Expr) (pre early post : List Place) :
    droppedIn (withDropsOf e pre early post) = pre ++ early ++ post ++ droppedIn e := by
  unfold withDropsOf
  split <;> simp_all [droppedIn]

mutual
/-- Elaboration finds the slots that an expression uses. -/
theorem elabExpr_uses (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) :
    (elabExpr ctx top e after).uses = uses ctx.sl e := by
  match e with
  | .call _ args | .method _ _ args | .listInit _ args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, uses, elabOps_uses]
  | .binary op a b =>
    simp only [elabExpr]
    split <;> (try split) <;> (try split) <;>
      simp [Elaborated.op, Elaborated.opAt, uses, elabExpr_uses, elabLate_uses]
  | .unary op a => simp [elabExpr, Elaborated.op, Elaborated.opAt, uses, elabExpr_uses]
  | .list t es =>
    simp only [elabExpr]
    split <;> simp [Elaborated.op, Elaborated.opAt, uses, elabOps_uses]
  | .copy p => simp [elabExpr, Elaborated.op, Elaborated.opAt]
  | .temp x v => simp [elabExpr, uses, elabExpr_uses]
  | .callValue t c args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, uses, elabOps_uses, elabExpr_uses]
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .withDrops .. | .funRef _ =>
    simp [elabExpr, droppedIn]
termination_by structural e

/-- Elaboration finds the slots that operands use. -/
theorem elabOps_uses (ctx : Ctx) (es : List Expr) (after held : List Place) :
    (elabOps ctx es after held).uses = usesList ctx.sl es := by
  match es with
  | [] => simp [elabOps, usesList]
  | e :: rest =>
    simp only [elabOps]
    split <;> (try split) <;> simp [usesList, elabExpr_uses, elabLate_uses, elabOps_uses]
termination_by structural es

/-- Elaboration finds the slots that an operand read late, a subscript or
a literal, uses. -/
theorem elabLate_uses (ctx : Ctx) (e : Expr) (after held : List Place) :
    (elabLate ctx e after held).uses = uses ctx.sl e := by
  match e with
  | .call f args => simp [elabLate, Elaborated.op, Elaborated.opAt, uses, elabOps_uses]
  | .list t es =>
    simp only [elabLate]
    split <;> simp [Elaborated.op, Elaborated.opAt, uses, elabOps_uses]
  | .method .. | .binary .. | .unary .. | .listInit .. | .copy _ | .int _ | .bool _
    | .str _ | .place _ | .transfer _ | .withDrops .. | .temp .. | .funRef _ | .callValue .. =>
    simp [elabLate]
termination_by structural e
end

mutual
/-- Elaboration finds the slots that the elaborated expression destroys. -/
theorem elabExpr_dropped (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) :
    (elabExpr ctx top e after).dropped = droppedIn (elabExpr ctx top e after).out := by
  match e with
  | .call _ args | .method _ _ args | .listInit _ args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped]
  | .binary op a b =>
    simp only [elabExpr]
    split
    · split <;> split <;> simp_all [Elaborated.op, droppedIn_withDropsOf, droppedIn, elabExpr_dropped]
    · split <;> split <;> simp [Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn,
        elabExpr_dropped, elabLate_dropped]
  | .unary op a =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabExpr_dropped]
  | .list t es =>
    simp only [elabExpr]
    split <;> simp [Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped]
  | .copy p => simp [elabExpr, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn]
  | .temp x v => simp [elabExpr, droppedIn, elabExpr_dropped]
  | .callValue t c args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped,
      elabExpr_dropped]
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .withDrops .. | .funRef _ =>
    simp [elabExpr, droppedIn]
termination_by structural e

/-- Elaboration finds the slots that the elaborated operands destroy. -/
theorem elabOps_dropped (ctx : Ctx) (es : List Expr) (after held : List Place) :
    (elabOps ctx es after held).dropped = droppedList (elabOps ctx es after held).out := by
  match es with
  | [] => simp [elabOps, droppedList]
  | e :: rest =>
    simp only [elabOps]
    split <;> (try split) <;> simp [droppedList, elabExpr_dropped, elabLate_dropped, elabOps_dropped]
termination_by structural es

/-- Elaboration finds the slots that the elaborated operand read late, a
subscript or a literal, destroys. -/
theorem elabLate_dropped (ctx : Ctx) (e : Expr) (after held : List Place) :
    (elabLate ctx e after held).dropped = droppedIn (elabLate ctx e after held).out := by
  match e with
  | .call f args =>
    simp [elabLate, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped]
  | .list t es =>
    simp only [elabLate]
    split <;> simp [Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped]
  | .method .. | .binary .. | .unary .. | .listInit .. | .copy _ | .int _ | .bool _
    | .str _ | .place _ | .transfer _ | .withDrops .. | .temp .. | .funRef _ | .callValue .. =>
    simp [elabLate]
termination_by structural e
end

end MojoGrimoire.Elab
