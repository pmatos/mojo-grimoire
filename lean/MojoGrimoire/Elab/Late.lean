import MojoGrimoire.Elab.Origins

/-!
Subscripts that Mojo reads late (#191): a subscript of a struct that
declares `__getitem__` and `__setitem__` calls its getter when its
operation reads the operand, once every operand is evaluated
(`MojoGrimoire.Check.lateGetter`), and so does an element of an `Int`,
`SIMD[DType.int, 1]`, which declares both (#1582). The places among the getter's arguments,
and those of the subscripts read late among them, live until then, and
until then also what the later operands use, since the arguments are
evaluated in operand order. The getter destroys what it last uses right
after it is called; one that returns a reference keeps alive only what
its reference points into, which the operation uses, as a call that
returns one does.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether `e` is a literal in brackets that makes a list or an array. A value of a struct or a pointer whose type
names origins has the same form (`construction`), but a call makes it (#1820). -/
def isWrittenLiteral : Expr → Bool
  | .list (.struct _) _ | .list (.listIter ..) _ => false
  | .list .. => true
  | _ => false

/-- The element `q[i]` of an `Int` as an operand read late (#1582):
`MojoGrimoire.Elab.markExpr` marks it so, with drops that are still empty,
and its elaboration keeps the mark with the drops it makes
(`MojoGrimoire.Elab.elabLate`). Its getter reads its base `q` and its index
`i`, as a subscript read late reads its arguments. -/
def markLate (q : Place) (i : Expr) : Expr :=
  .withDrops (.place (.index q i)) [] [] []

mutual
/-- The slots that the arguments `args` of a subscript read late use where
they are: those of the places among them, those that a reference returned by
a call among them points into, and those of the subscripts read late among
them, whose getters are called with it. A literal among them is built then
too, so its elements count, at any depth (#783). The
indices of a place are read when it is evaluated, before the getter is
called. -/
def placeSlots (prog : Program) (sl : Slots) (env : TyEnv) : List Expr → List Place
  | [] => []
  | e :: es => union (argSlots prog sl env e) (placeSlots prog sl env es)

/-- The slots that the argument `e` of a subscript read late uses where it
is (`placeSlots`): an element of an `Int` read late uses its base and what
its index uses, as a subscript read late uses its arguments, and a transfer
uses the place that it moves when the getter is called (#1582). -/
def argSlots (prog : Program) (sl : Slots) (env : TyEnv) : Expr → List Place
  | .call f args =>
    union (if lateGetter prog f then placeSlots prog sl env args else [])
      (locSlots prog sl env (.call f args))
  | .list _ xs => placeSlots prog sl env xs
  | .withDrops (.place (.index q i)) _ _ _ => union (sl.of q) (argSlots prog sl env i)
  | .transfer p => sl.of p
  | e => locSlots prog sl env e
end

/-- Whether `e` is read late: a subscript whose getter Mojo calls when it
reads the operand, or an element of an `Int` marked so (`markLate`). -/
def isGetter (prog : Program) (e : Expr) : Bool :=
  match e with
  | .call f _ => lateGetter prog f
  | .withDrops (.place (.index _ _)) _ _ _ => true
  | _ => false

/-- Whether `e` is read late and gives a value, and so destroys what it
last uses itself: a subscript whose getter returns a value, or an element
of an `Int`. A literal of one `Int` that holds one is read as it is. -/
def lateValue (prog : Program) (e : Expr) : Bool :=
  match e with
  | .call f _ => lateGetter prog f && !(callSig prog f).toOption.any (·.origin.isSome)
  | .withDrops (.place (.index _ _)) _ _ _ => true
  | .list .int [x] => lateValue prog x
  | _ => false

/-- The operand that binds a reference, without the drops added around
it. The signature of that operand gives the type of the reference. An
element of an `Int` read late keeps its mark: it binds no reference. -/
def boundOperand : Expr → Expr
  | e@(.withDrops (.place (.index _ _)) _ _ _) => e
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

/-- The arguments `args` of the late getter `f` that it reads when it is
called: all but those that it builds in its turn into a value of its own
(`ArgTurn.built`), which read their places then. A late getter that it
calls in its turn and that returns a reference (`ArgTurn.referenced`)
stays: the getter reads through that reference. -/
def lateArgs (prog : Program) (f : Name) (args : List Expr) : List Expr :=
  if !args.any (builtShape prog) then args else
  let prms := ((findCallee prog f).map (·.params)).getD []
  args.zipIdx.filterMap fun (a, i) => if builtTurn prog f prms[i]? a then none else some a

/-- `lateArgs` leaves out exactly the arguments built in their turn
(`argTurns`): it looks up the getter's parameters only when an argument
has the shape of one (`builtShape`). -/
theorem lateArgs_eq (prog : Program) (f : Name) (args : List Expr) :
    lateArgs prog f args =
      (args.zip (argTurns prog f args)).filterMap fun (a, t) => if t == .built then none else some a := by
  have h : ∀ (prms : List Param) (n : Nat),
      (args.zip (args.zipIdx n |>.map fun (a, i) => argTurn prog f prms[i]? a)).filterMap
          (fun (a, t) => if t == .built then none else some a) =
        (args.zipIdx n).filterMap fun (a, i) => if builtTurn prog f prms[i]? a then none else some a := by
    intro prms
    induction args with
    | nil => intro n; rfl
    | cons a as ih => intro n; simp [List.zipIdx_cons, List.filterMap_cons, ih, builtTurn_eq]
  have hnone : (args.any (builtShape prog)) = false → ∀ (prms : List Param) (n : Nat),
      (args.zipIdx n).filterMap (fun (a, i) => if builtTurn prog f prms[i]? a then none else some a) = args := by
    clear h
    intro hn prms
    induction args with
    | nil => intro n; rfl
    | cons a as ih =>
      intro n
      simp only [List.any_cons, Bool.or_eq_false_iff] at hn
      have hf : builtTurn prog f prms[n]? a = false := by simp [builtTurn, hn.1]
      simp only [List.zipIdx_cons, List.filterMap_cons, hf, ih hn.2 (n + 1)]
      rfl
  unfold lateArgs argTurns
  rw [h]
  cases hb : args.any (builtShape prog)
  · simp [hnone hb]
  · rfl

end MojoGrimoire.Elab
