import MojoGrimoire.Elab.ComparedOperands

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

/-- Whether an operator builds the literal `a` on its left, one of one `Int`
included, once the getter of the subscript `b` on its right has returned
(`Interp.loadPair`). -/
def getterFirst (ctx : Ctx) (a b : Expr) : Bool :=
  (a matches .list ..) && isGetter ctx.prog b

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

/-- How a call reads its operands once they are evaluated, beyond `loadRank`:
as they are written; as the subscript assignment `q[i] = e`, which builds a
literal `e` before it reads the index; or by their `turns` (`operandTurns`),
those of the operands not yet elaborated, as a reflected operator, whose
method takes the right operand first. Its getters are called, its literals
built and its copies made by these turns. `earlier` gives the turn of each
operand before them that is read late, with what it reads then. -/
inductive OperandOrder where
  | written | assignment | turned (turns : List Nat) (earlier : List (Nat × List Place) := [])

/-- How a call of `f` reads its operands. -/
def operandOrder (f : Name) : OperandOrder :=
  if setterCallee f then .assignment else match operandTurns f with
    | [] => .written
    | ts => .turned ts

/-- Whether a call reads its operands as a subscript assignment does. -/
def OperandOrder.assigns : OperandOrder → Bool
  | .assignment => true
  | _ => false

/-- The operands after one of a call's, `rest`, that are read after it, when
it is a literal or a subscript read late. -/
def readAfter (prog : Program) (order : OperandOrder) (rest : List Expr) : List Expr :=
  match order with
  | .assignment => if rest.length == 1 && rest.any standingLiteral then [] else rest
  | .turned (t :: ts) _ => (rest.zip ts).filterMap fun (e, u) =>
    if (isGetter prog e || wrapLiteral e) && u < t then none else some e
  | _ => rest

/-- The order for the operands after one that reads `uses` late. -/
def OperandOrder.past (order : OperandOrder) (uses : List Place) : OperandOrder :=
  match order with
  | .turned (t :: ts) earlier => .turned ts (if uses.isEmpty then earlier else (t, uses) :: earlier)
  | order => order

/-- The slots live once an operand is read, given those live once all are,
`after`: also what the operands before it read whose turns come later. -/
def OperandOrder.live (order : OperandOrder) (after : List Place) : List Place :=
  match order with
  | .turned (t :: _) earlier =>
    union after ((earlier.filter (t < ·.1)).flatMap (·.2))
  | _ => after

/-- What the subscript `e` read late and passed `mut` reads besides its own
operand, when its getter returns a reference that the call changes in place
(`refElement`, #1582): what its getter's own operands read late lives until
it is called. A subscript with a setter, or an element of an `Int`, reads
its index again once the call is done, and then destroys what it last uses
itself, as its own drops say. -/
def mutUse (ctx : Ctx) : Expr → List (List Place × Bool)
  | .call f args => if refElement ctx.prog f then [(lateUses ctx args, true)] else []
  | _ => []

/-- What the subscripts read late among the arguments `es` of a call,
passed `mut` to the parameters `ps`, read besides their own operands
(`mutUse`). -/
def mutHeld (ctx : Ctx) : List Expr → List Param → List (List Place × Bool)
  | [], _ | _ :: _, [] => []
  | e :: es, p :: ps =>
    (if p.conv == .mutable && isGetter ctx.prog e then mutUse ctx e else []) ++ mutHeld ctx es ps

/-- Whether the argument `e`, passed to the parameter `p`, is stored back
once the call is done: a subscript read late passed `mut` whose setter
stores its temporary back, or an element of an `Int` (#1582), and not one
whose getter returns a reference that the call changes in place. -/
def backArg (prog : Program) (p : Param) (e : Expr) : Bool :=
  let ref := match e with
    | .call f _ => refElement prog f
    | _ => false
  p.conv == .mutable && isGetter prog e && !ref

/-- Whether a call whose arguments `es` its parameters `ps` take writes
back (`backArg`). Such a call destroys what it last uses itself, before it
writes back, even at the top of a statement (#1582). -/
def writesBack (prog : Program) : List Expr → List Param → Bool
  | [], _ | _ :: _, [] => false
  | e :: es, p :: ps => backArg prog p e || writesBack prog es ps

mutual
/-- What reading the operand `e` again reads, once a call is done, to store
an argument back (#1582): a place, its slots and what its indices read
again; a subscript read late, what its arguments read again. Any other
call in an index runs once, as the arguments are evaluated, so nothing it
reads is read again, and a literal in an index reads no place. -/
def rereads (prog : Program) (sl : Slots) : Expr → List Place
  | .withDrops e _ _ _ => rereads prog sl e
  | .place p => union (sl.of p) (rereadIndices prog sl p)
  | .call f args => if lateGetter prog f then rereadsList prog sl args else []
  | _ => []

/-- What the indices of the place `p` read again (`rereads`). -/
def rereadIndices (prog : Program) (sl : Slots) : Place → List Place
  | .index q i => union (rereadIndices prog sl q) (rereads prog sl i)
  | .field q _ | .transferred q => rereadIndices prog sl q
  | .var _ | .deref .. => []

/-- What the operands `es` read again (`rereads`). -/
def rereadsList (prog : Program) (sl : Slots) : List Expr → List Place
  | [] => []
  | e :: es => union (rereads prog sl e) (rereadsList prog sl es)
end

/-- What each of the arguments `es`, passed to the parameters `ps`, reads
again when it is stored back (`backArg`): the places among its getter's
arguments (`placeUses`) and what its indices read again, at any depth
(`rereads`). They live until it is, even when another argument reads them
last (#1582). None for any other argument. -/
def backReads (ctx : Ctx) : List Expr → List Param → List (Option (List Place))
  | [], _ | _ :: _, [] => []
  | e :: es, p :: ps =>
    (if backArg ctx.prog p e then some (union (placeUses ctx [e]) (rereads ctx.prog ctx.sl e))
      else none) :: backReads ctx es ps

/-- All that the write-backs `bs` read again (`backReads`). -/
def backUses (bs : List (Option (List Place))) : List Place :=
  bs.foldl (fun acc b => union acc (b.getD [])) []

/-- What lives once each write-back among `bs` is done, besides what lives
once the call is: the last argument writes back first, so what the
write-backs of the earlier ones read lives on. None for an argument that
is not stored back. -/
def backLive (live : List Place) : List (Option (List Place)) → List (Option (List Place))
  | [] => []
  | b :: bs => b.map (fun _ => live) :: backLive (union live (b.getD [])) bs

/-- Whether the operand `e` of a call, with `rest` after it, is the literal
that a subscript assignment assigns. It is made explicit as the
value of a declaration is (`Ctx.valueOf`), while what the index reads
lives. -/
def assigned (order : OperandOrder) (e : Expr) (rest : List Expr) : Bool :=
  order.assigns && rest.isEmpty && standingLiteral e

/-- The owned slots, but those of `kept`, that the reference which the index `e` of a place returns may point
into: the index is read at once, so they die then (#1594). -/
def referents (ctx : Ctx) (e : Expr) (kept : List Place) : List Place :=
  if returnsRef ctx.prog ctx.env e then
    outerOnly (ctx.owned.filter fun s => (locSlots ctx.prog ctx.sl ctx.env e).contains s && !kept.contains s)
  else []

end MojoGrimoire.Elab
