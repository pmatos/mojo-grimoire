import MojoGrimoire.Check.State

/-!
The order in which an operation reads its operands once all of them are
evaluated. `Interp.Operand.rank` and `Elab.loadRank` state the same order,
and a change of one needs the others.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The callee of `e` when it is a call, wrapped with its drops or in a
named temporary or not. -/
def calleeOf? : Expr → Option Name
  | .call f _ | .withDrops (.call f _) _ _ _ => some f
  | .temp _ e => calleeOf? e
  | _ => none

/-- Whether `e` is the call of a late getter (`calleeOf?`). -/
def getterCall (prog : Program) (e : Expr) : Bool :=
  (calleeOf? e).any (lateGetter prog)

/-- Whether `e` is the call of a late getter that returns a reference
(`getterCall`). -/
def refGetter (prog : Program) (e : Expr) : Bool :=
  getterCall prog e && (calleeOf? e).any fun f => (findCallee prog f).any (·.origin.isSome)

/-- A late getter, including one loaded while building a literal, and an
element of an `Int` that elaboration marks as read late, whose getter is
called then too (`MojoGrimoire.Elab.markLate`, #1582). -/
def getterOperand (prog : Program) : Expr → Bool
  | .withDrops (.place (.index _ _)) _ _ _ => true
  | .list _ es | .withDrops (.list _ es) _ _ _ => es.any (getterOperand prog)
  | e => getterCall prog e

/-- Whether the getter `f` returns a reference through a `mut` or `ref`
`self`, and into no index. -/
def selfElement (prog : Program) (f : Name) : Bool :=
  (findCallee prog f).any fun fd => fd.origin.any fun os =>
    fd.params.head?.any (·.conv matches .mutable | .ref) && !fd.params.tail.any ((originRoots os).contains ·.name)

/-- What marks the name of a getter whose result is a reference into the
arguments of the call, such as `ref [i]`, when each argument that its origin
names may change. -/
def changingMark : Name := "#ref#"

/-- Whether an operation that takes the result of the getter `f` `mut` changes
the element through the reference that `f` returns, and no setter stores it
back: `f` returns a part of `self` (`selfElement`), or a call that has the mark. -/
def refElement (prog : Program) (f : Name) : Bool :=
  f.startsWith changingMark || selfElement prog f

/-- Whether `e` is the call of a late getter whose setter stores its result
back, passed `mut`: one that returns no reference through a `mut` or
`ref` `self` (`refElement`). -/
def storedGetter (prog : Program) (e : Expr) : Bool :=
  (calleeOf? e).any fun g => lateGetter prog g && !refElement prog g

/-- A literal that is built when its operation reads its operands. A literal
`[e]` of one `Int` is read as `e` is. -/
def literalOperand : Expr → Bool
  | .list .int [_] | .withDrops (.list .int _) _ _ _ => false
  | .list .. | .withDrops (.list ..) _ _ _ => true
  | _ => false

/-- Whether a fieldwise construction copies a place into a field of type
`t` in the pass that calls its late getters (#1148), as a call does for a
`var` parameter. A String field is copied so too (#238). It reads any
other field with the plain operands: another type that is no struct, and
a register-passable struct that needs no destruction. `trivial` holds
`trivialStructs` of the program. -/
def copiedField (prog : Program) (trivial : Thunk (List Name)) : Ty → Bool
  | .struct s => !(dataStruct prog s).any fun sd =>
      sd.registerPassable || passedInRegisters sd && trivial.get.contains s
  | .string => true
  | _ => false

/-- The order of explicit operand loads. A call loads its pending getters,
builds its literals and copies its `var` arguments in operand order, followed
by the remaining operands. Fieldwise construction copies the fields of
`copiedField` so. Operands that have `turns` (`operandTurns`), such as those
of a reflected operator, are loaded by them in each step. An operator whose right operand is a late getter calls it before
it builds a literal on its left (`getterFirst`). -/
inductive LoadOrder where
  | source (moves : List Place) | getters | binary (getterFirst : Bool)
  | arguments (params : List Param) (fieldwise : Bool) (turns : List Nat := [])

/-- The parameter of a pending operand when it is a call argument. -/
def LoadOrder.param : LoadOrder → Nat → Option Param
  | .arguments ps .., i => ps[i]?
  | _, _ => none

/-- Whether `e` is a subscript read late, not a literal that holds one. -/
def readsLate (prog : Program) : Expr → Bool
  | .temp _ e => readsLate prog e
  | .list .. | .withDrops (.list ..) .. => false
  | e => getterOperand prog e

/-- The priority of a pending operand. One read late that a call takes `ref` is read first, since it
needs a temporary (#1582). A one-element literal of `Int`
borrowed by a call retains its inner operand until argument loading. -/
def LoadOrder.rank (order : LoadOrder) (prog : Program) (i : Nat) (e : Expr) : Nat :=
  match order with
  | .source _ => 0
  | .binary true => if i == 0 then 2 else 1
  | .getters | .binary false => if getterOperand prog e || literalOperand e then 1 else 2
  | .arguments ps fieldwise _ =>
    let p := ps[i]?
    let scalar := !fieldwise && p.any (·.conv != .owned)
    let operand := match intSingle? e with
      | some a => if scalar then a else e
      | none => e
    let copied := p.any fun prm => if fieldwise
      then copiedField prog (Thunk.mk fun _ => trivialStructs prog.structs) prm.ty else prm.conv == .owned
    if !fieldwise && p.any (·.conv == .ref) && readsLate prog e then 0 else
    if getterOperand prog operand || literalOperand operand || copied then 1 else 2

/-- The turns of the operands in each rank, none when they are loaded as they
stand. -/
def LoadOrder.turns : LoadOrder → List Nat
  | .arguments _ _ turns => turns
  | _ => []

/-- The steps in which operands are loaded, and the step of the operand `e`
at the index `i`. Operands with turns take a step of their own for each
rank. -/
def LoadOrder.steps (order : LoadOrder) : List Nat :=
  let n := order.turns.length
  if n == 0 then [0, 1, 2] else List.range (3 * n)

/-- The parameter of the getter of the struct whose setter `s[I] = V`
calls (`setterCallee`) that takes the index that the setter `callee` takes
for `prm`, at the same position, or none when `prm` takes the value. -/
def getterParam (prog : Program) (callee : Name) (prm : Option Param) : Option Param := do
  let p ← prm
  let i ← (← findCallee prog callee).params.findIdx? (·.name == p.name)
  (← findCallee prog (← pairedMethod prog getterFor callee)).params[i]?

/-- Whether the argument of `callee` for its parameter `prm` is evaluated
in its turn: one passed `ref` as the index of a late getter, or as the
index of the setter that `s[I] = V` calls when its getter takes that index
`ref` (`getterParam`), whatever the setter takes. The late getters in it
are called then, so that their changes do not wait for the operation. -/
def takenInTurn (prog : Program) (callee : Name) (prm : Option Param) : Bool :=
  if setterCallee callee then (getterParam prog callee prm).any (·.conv == .ref)
  else lateGetter prog callee && prm.any (·.conv == .ref)

/-- The argument `e` without the drops and the named temporaries that wrap
it. -/
def argCore : Expr → Expr
  | .withDrops e _ _ _ => argCore e
  | .temp _ e => argCore e
  | e => e

/-- How an argument is evaluated (`argTurn`). -/
inductive ArgTurn where
  /-- Not in its turn: its late getters and its literal wait for the call. -/
  | late
  /-- In its turn, a place: it is located then, and stays a reference. -/
  | located
  /-- In its turn, a literal or a late getter that returns a value: it is
  built then into a value of its own. -/
  | built
  /-- In its turn, a late getter that returns a reference: it is called
  then, and the reference it gives stays one until the call, as a place
  does, so what it points into is still in use. -/
  | referenced
  /-- In its turn, any other expression: it is evaluated then, as any
  argument is. -/
  | evaluated
  deriving BEq

/-- How the argument `e` of `callee`, for its parameter `prm`, is
evaluated: when it is taken in its turn (`takenInTurn`), from what it is
without its wrappers (`argCore`). Every check of an argument's turn reads
this one classification. -/
def argTurn (prog : Program) (callee : Name) (prm : Option Param) (e : Expr) : ArgTurn :=
  if !takenInTurn prog callee prm then .late
  else match argCore e with
    | .place _ => .located
    | .list .. => .built
    | e => if !getterCall prog e then .evaluated
      else if refGetter prog e then .referenced else .built

/-- Whether an argument has the shape of one built in its turn: a literal
or a late getter that returns no reference. -/
def builtShape (prog : Program) (e : Expr) : Bool :=
  match argCore e with
  | .place _ => false
  | .list .. => true
  | e => getterCall prog e && !refGetter prog e

/-- Whether the argument `e` of `callee` for `prm` is built in its turn
(`ArgTurn.built`), its shape (`builtShape`) looked at first. -/
def builtTurn (prog : Program) (callee : Name) (prm : Option Param) (e : Expr) : Bool :=
  builtShape prog e && takenInTurn prog callee prm

/-- `builtTurn` is whether `argTurn` gives `ArgTurn.built`. -/
theorem builtTurn_eq (prog : Program) (callee : Name) (prm : Option Param) (e : Expr) :
    builtTurn prog callee prm e = (argTurn prog callee prm e == .built) := by
  unfold builtTurn builtShape argTurn
  generalize argCore e = c
  cases takenInTurn prog callee prm <;> cases c <;>
    simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true, ite_true] <;>
    first | rfl | (cases getterCall prog _ <;> cases refGetter prog _ <;> rfl)

/-- Whether an argument so evaluated is a late getter called in its turn,
or a literal built then: built or referenced. -/
def ArgTurn.called : ArgTurn → Bool
  | .built | .referenced => true
  | _ => false

/-- The setter of the late getter `g`, with the parameters of `g` and of
the setter, the receiver first. -/
def setterParams? (prog : Program) (g : Name) : Option (Name × List Param × List Param) := do
  let setter ← pairedMethod prog setterFor g
  pure (setter, (← findCallee prog g).params, (← findCallee prog setter).params)

/-- How each of the arguments `args` of `callee` is evaluated (`argTurn`). -/
def argTurns (prog : Program) (callee : Name) (args : List Expr) : List ArgTurn :=
  let prms := ((findCallee prog callee).map (·.params)).getD []
  args.zipIdx.map fun (a, i) => argTurn prog callee prms[i]? a

/-- Whether each of the arguments `args` of `callee` is a literal or a late
getter that it calls in its turn (`ArgTurn.called`). -/
def calledArgs (prog : Program) (callee : Name) (args : List Expr) : List Bool :=
  (argTurns prog callee args).map (·.called)

/-- Runs `x`, the check of the argument `e` of `callee` for `prm`, in its
turn when it is taken so (`argTurn`): the late getters in it make their
changes then, as a nested call does, so that the references and the
operands located after it see them. -/
def withTurn {α : Type} (prog : Program) (callee : Name) (prm : Param) (e : Expr)
    (x : CheckM α) : CheckM α :=
  if argTurn prog callee (some prm) e != .late then withSlotted false x else x

/-- The step in which the operand at the index `i` that has the rank `r`
is loaded. -/
def LoadOrder.stepAt (order : LoadOrder) (i r : Nat) : Nat :=
  let ts := order.turns
  if ts.isEmpty then r else ts.length * r + ts.getD i 0

def LoadOrder.step (order : LoadOrder) (prog : Program) (i : Nat) (e : Expr) : Nat :=
  order.stepAt i (order.rank prog i e)

/-- Whether the operand `e`, passed to `prm`, is stored back once its call
is done (#1582): a subscript read late passed `mut` whose setter stores it,
or an element of an `Int`, wrapped with its drops or not. Its getters read
their operands and destroy what they last use only then
(`MojoGrimoire.Check.backDrops`). -/
def loadsBack (prog : Program) (prm : Option Param) (e : Expr) : Bool :=
  prm.any (·.conv == .mutable) && match e with
    | .withDrops (.place (.index ..)) .. => true
    | e => (calleeOf? e).any fun f => lateGetter prog f && !refElement prog f

/-- The pending-argument order of a named call, including fieldwise construction. -/
def callLoadOrder (prog : Program) (callee : Name) (ps : List Param) : LoadOrder :=
  .arguments ps ((calleeStruct prog callee).any fun sd => sd.init.isNone) (operandTurns callee)

/-- The arguments among `args` that a call of `callee` still reads once
every one is evaluated: all of them, except a literal that a subscript
assignment assigns, which is built as it is evaluated (#1421). -/
def pendingArgs (callee : Name) (args : List Expr) : List Expr :=
  if setterCallee callee && args.getLast?.any standingLiteral then args.dropLast else args

/-- The load order of the operator that takes `a` and `b`. A literal on
the left, one of one `Int` included, is built once a getter on the right
has returned. -/
def binaryLoadOrder (prog : Program) (a b : Expr) : LoadOrder :=
  .binary ((a matches .list .. | .withDrops (.list ..) ..) && !literalOperand b && getterOperand prog b)

end MojoGrimoire.Check
