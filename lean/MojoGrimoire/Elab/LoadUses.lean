import MojoGrimoire.Elab.Operands

/-!
What the operands of an operation read once all of them are evaluated, and
in which order. `Interp.Operand.rank` and `Check.LoadOrder.rank` state the
same order, and a change of one needs the others.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- When the operand `e`, which is no literal, is read among its
operation's: a subscript read late, `1`, before any other, `2`, and a place
that a transfer moves, `3`, after every literal and place is read. -/
def plainRank (ctx : Ctx) (e : Expr) : Nat :=
  if isGetter ctx.prog e then 1 else if e matches .transfer _ then 3 else 2

/-- When the operand `e` is read among its operation's: a literal as a
subscript read late is, in operand order, and any other as `plainRank`
says. A literal `[e]` of one `Int` is read as `e` is. -/
def loadRank (ctx : Ctx) : Expr → Nat
  | .list .int es => match leavesList es with
    | [e] => plainRank ctx e
    | _ => 1
  | .list .. => 1
  | e => plainRank ctx e

/-- The places the operand `e` reads when its operation reads its operands:
a place, the elements of a literal, the place that a transfer moves, the
arguments of a subscript read late, and what a call that returns a
reference points into. -/
def loadUses (ctx : Ctx) : Expr → List Place
  | e@(.list _ _) => literalReads ctx e
  | .place p => loadPlaces ctx (.place p)
  | .transfer p => loadPlaces ctx (.place p)
  | e => if isGetter ctx.prog e then placeUses ctx [e]
    else locSlots ctx.prog ctx.sl ctx.env e

/-- The places the operands `rest` read at load after `e`: those read in
the same pass, later in the operand order, and those read in a later pass
(`loadRank`). -/
def laterLoadUses (ctx : Ctx) (e : Expr) (rest : List Expr) : List Place :=
  let r := loadRank ctx e
  (rest.filter fun x => loadRank ctx x >= r).flatMap fun x => loadUses ctx x

/-- Whether an operator builds the literal `a` on its left once the getter
of the subscript `b` on its right has returned (`Interp.loadPair`). -/
def getterFirst (ctx : Ctx) (a b : Expr) : Bool :=
  wrapLiteral a && isGetter ctx.prog b

/-- The places that the first operand `a` of an operator still reads once
the second, `b`, is read: a literal `b` is read before a place `a`
(`loadRank`), and a getter before a literal (`getterFirst`). -/
def firstLoadUses (ctx : Ctx) (a b : Expr) : List Place :=
  if loadRank ctx b < loadRank ctx a || getterFirst ctx a b then loadUses ctx a else []

/-- The places that the second operand `b` of an operator still reads once
the literal `a` is built. -/
def secondLoadUses (ctx : Ctx) (a b : Expr) : List Place :=
  if getterFirst ctx a b then [] else laterLoadUses ctx a [b]

/-- The places the arguments `rest` read when the call reads its
arguments, after a literal argument is built. -/
def argLoads (ctx : Ctx) (rest : List Expr) : List Place :=
  (rest.map (loadUses ctx)).flatten

/-- The places that the operands `rest` read once the getter of a subscript
read late before them is called: those of the getters called after it and
of the literals built after it (#782). -/
def lateUses (ctx : Ctx) (rest : List Expr) : List Place :=
  union (placeUses ctx (rest.filter (isGetter ctx.prog))) ((rest.map (literalReads ctx)).flatten)

/-- What the reference that the getter of the subscript `e`, read late,
returns points into, which lives until the operation is done; nothing when
it returns a value. -/
def getterKeeps (ctx : Ctx) (e : Expr) : List Place :=
  if lateValue ctx.prog e then [] else (locOperand ctx e false).1

/-- The operands after one of a call's, `rest`, that are read after it. In a
subscript assignment, `setter`, a literal assigned is built before the
index is read. -/
def readAfter (setter : Bool) (rest : List Expr) : List Expr :=
  if setter && rest.length == 1 && rest.any standingLiteral then [] else rest

/-- Whether the operand `e` of a call, with `rest` after it, is the literal
that a subscript assignment, `setter`, assigns. It is made explicit as the
value of a declaration is (`Ctx.valueOf`), while what the index reads
lives. -/
def assigned (setter : Bool) (e : Expr) (rest : List Expr) : Bool :=
  setter && rest.isEmpty && standingLiteral e

end MojoGrimoire.Elab
