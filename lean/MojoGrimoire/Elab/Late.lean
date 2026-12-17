import MojoGrimoire.Elab.Origins

/-!
Subscripts that Mojo reads late (#191): a subscript of a struct that
declares `__getitem__` and `__setitem__` calls its getter when its
operation reads the operand, once every operand is evaluated
(`MojoGrimoire.Check.lateGetter`). The places among the getter's arguments,
and those of the subscripts read late among them, live until then, and
until then also what the later operands use, since the arguments are
evaluated in operand order. The getter destroys what it last uses right
after it is called; one that returns a reference keeps alive only what
its reference points into, which the operation uses, as a call that
returns one does.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The slots that the arguments `args` of a subscript read late use where
they are: those of the places among them, those that a reference returned by
a call among them points into, and those of the subscripts read late among
them, whose getters are called with it. A literal among them is built then
too, so its elements count, at any depth (#783). The
indices of a place are read when it is evaluated, before the getter is
called. -/
def placeSlots (prog : Program) (sl : Slots) (env : TyEnv) : List Expr → List Place
  | [] => []
  | .call f args :: es =>
    let own := union (if lateGetter prog f then placeSlots prog sl env args else [])
      (locSlots prog sl env (.call f args))
    union own (placeSlots prog sl env es)
  | .list _ xs :: es => union (placeSlots prog sl env xs) (placeSlots prog sl env es)
  | e :: es => union (locSlots prog sl env e) (placeSlots prog sl env es)

/-- Whether `e` is a subscript that Mojo reads late, a call of a getter
that it makes when it reads the operand. -/
def isGetter (prog : Program) (e : Expr) : Bool :=
  match e with
  | .call f _ => lateGetter prog f
  | _ => false

/-- Whether `e` is a subscript read late whose getter returns a value, and
so destroys what it last uses itself. -/
def lateValue (prog : Program) (e : Expr) : Bool :=
  match e with
  | .call f _ => lateGetter prog f && !(callSig prog f).toOption.any (·.origin.isSome)
  | _ => false

/-- The operand that binds a reference, without the drops added around
it. The signature of that operand gives the type of the reference. -/
def boundOperand : Expr → Expr
  | .withDrops e _ _ _ => boundOperand e
  | e => e

/-- Whether the operand `e`, without the drops added around it, is a subscript
read late whose getter returns a reference. The getter is called in its turn,
and the reference read with the other operands. -/
def refGetter (prog : Program) (e : Expr) : Bool :=
  isGetter prog (boundOperand e) && !lateValue prog (boundOperand e)

/-- The elements `es` of a literal in the order in which it reads them: what
the reference that a late getter returns points into comes after the rest
(#1540). -/
def literalOrder (prog : Program) (es : List Expr) : List Expr :=
  let (refs, values) := es.partition (refGetter prog)
  values ++ refs

/-- The step of `order` in which the operand `e` at the index `i` is read: a
getter that returns a reference is called in an earlier step, but what it
points into is read with the plain operands (#1540). -/
def readStep (prog : Program) (order : LoadOrder) (i : Nat) (e : Expr) : Nat :=
  order.step prog i (if refGetter prog e then .place (.var "") else boundOperand e)

/-- The operands `es` of a call, each the expression that `expr` gives, in the
order in which it reads them: first the copies and the literals, then the
plain places (`LoadOrder.step`). -/
def inLoadOrder {α : Type} (prog : Program) (order : LoadOrder) (expr : α → Expr) (es : List α) : List α :=
  order.steps.flatMap fun step =>
    (es.zipIdx.filter fun (e, i) => readStep prog order i (expr e) == step).map (·.1)

end MojoGrimoire.Elab
