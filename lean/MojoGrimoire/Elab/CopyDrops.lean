import MojoGrimoire.Core.Equality
import MojoGrimoire.Check.Ownership
import MojoGrimoire.Elab.LoadUses

/-!
A call's by-value releases, in the order in which it loads its operands.
It copies operands into `var` parameters and builds its literals before it
reads the plain places, so what the copies last use dies first (#1540). The
operation already knows which slots die at load (`opDrops`). A late getter
or a literal after a copy releases the source before it runs or is built
(#258). That schedule has one entry per operand, and an empty one releases
nothing early.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- An operand whose load calls a getter, including a getter in a
literal, or one that fills a named temporary. -/
def loadsGetter (prog : Program) : Expr → Bool
  | .list _ es => es.any (loadsGetter prog)
  | .temp _ e => loadsGetter prog e
  | e => isGetter prog e

/-- Carry releases to the first getter that runs or literal that is built,
through the arguments of a getter and the elements of a literal. When there
is none the getter or the literal itself releases them. -/
def beforeFirst (prog : Program) (es : List Expr) (due : List Place) : List (List Place) :=
  if due.isEmpty then [] else
  match es.findIdx? (fun e => loadsGetter prog e || wrapLiteral e) with
  | some i => List.replicate i [] ++ [due]
  | none => []

/-- Two release schedules merged, entry by entry. -/
def mergeDrops : List (List Place) → List (List Place) → List (List Place)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => union x y :: mergeDrops xs ys

/-- A call's argument load order and the places copied into its receiver
if it takes one by value. A fieldwise initializer copies only the struct
fields among its getters (`LoadOrder.rank`). -/
def copyInputs (ctx : Ctx) : Expr → LoadOrder × List Place
  | .call f _ =>
    let ps := ((callSig ctx.prog f).toOption.map (·.params)).getD []
    (callLoadOrder ctx.prog f ps, [])
  | .method p m args =>
    match (placeTyOf ctx.prog ctx.env p).bind fun t => (methodSig ctx.prog t m args.length).toOption with
    | some sig =>
      let copy := sig.self.any fun prm => prm.conv == .owned || prm.conv == .deinit
      (.arguments sig.params false, if copy then ctx.owned.filter (ctx.sl.of p).contains else [])
    | none => (.getters, [])
  | .callValue t _ _ => (.arguments (valueParams t) false, [])
  | _ => (.getters, [])

/-- The order in which the operands `es` of `src` are read, `order` but that a subscript read late
that `src` takes `ref` comes first (`LoadOrder.rank`, #1582). -/
def refFirst (ctx : Ctx) (src : Expr) (es : List Expr) (order : OperandOrder) : OperandOrder :=
  if es.length ≤ 1 || order.assigns || !es.any (isGetter ctx.prog) then order else
  let loads := (copyInputs ctx src).1
  let first := es.zipIdx.map fun (e, i) => loads.rank ctx.prog i e == 0
  if !first.any id then order else
  let turns := match order with
    | .turned ts _ => ts
    | _ => List.range es.length
  .turned (List.zipWith (fun t b => if b then t else t + es.length) turns first)

/-- How an operand is loaded: whether that calls a getter, whether it
makes a copy, which comes before the plain reads, and whether it is a getter called before all others. -/
structure Load where
  expr : Expr
  getter : Bool
  copy : Bool
  first : Bool

/-- What the operand `e` uses when it is loaded, in turns: a literal reads
its elements one by one, and a reference that a getter returned what it
points into, since the getter has already read its index. -/
def operandLoads (ctx : Ctx) (e : Expr) : List (List Place) :=
  if refGetter ctx.prog e then [(locOperand ctx e true).1] else (leaves e).map (loadUses ctx)

/-- The releases, of those in `pre`, due before each getter among the
elements `es` of a literal. A literal loads its elements one by one, in
order, so what only the elements before a getter read dies before it runs,
unless a later element reads it or a reference that a getter returns points
into it, which the literal reads once every element is loaded. -/
def elementDrops (ctx : Ctx) (es : List Expr) (pre : List Place) : List (List Place) := Id.run do
  if pre.isEmpty || !es.any (loadsGetter ctx.prog) then return []
  let keep := (es.filter (refGetter ctx.prog)).flatMap fun e => (operandLoads ctx e).flatten
  let mut seen : List Place := []
  let mut out := []
  let mut rest := es
  for e in es do
    rest := rest.tail
    if loadsGetter ctx.prog e then
      let due := diff seen (keep ++ rest.flatMap (loadUses ctx))
      seen := diff seen due
      out := pre.filter due.contains :: out
    else
      seen := union seen ((loadUses ctx e).filter pre.contains)
      out := [] :: out
  return out.reverse

/-- The loads of the operands `args`. A literal copies its elements, and a
getter's returned reference is copied into a `var` parameter. Any other
operand is a plain read, which is loaded last. -/
def pendingLoads (ctx : Ctx) (order : LoadOrder) (args : List Expr) : List Load :=
  args.zipIdx.map fun (e, i) =>
    let getter := loadsGetter ctx.prog e
    let first := order.rank ctx.prog i (if refGetter ctx.prog e then .place (.var "") else e) == 1
    ⟨e, getter, first && (!getter || refGetter ctx.prog e) && !(e matches .transfer _), order.rank ctx.prog i e == 0⟩

/-- The releases `pre` of a call once its operands are loaded, in the order of
those loads: first the copies and the elements of literals, then the plain
reads. A slot that several loads use dies at the last of them
(#1540), and the slots of one load, such as those that a returned reference
may point into, die in the order of `owned`. One release needs no order, so a
chain of calls does not compute the loads of each (#305). -/
def copiesFirst (ctx : Ctx) (src : Expr) (args : List Expr) (pre : List Place) : List Place :=
  if pre.length ≤ 1 then pre else
  let loads := (inLoadOrder ctx.prog (copyInputs ctx src).1 id args).filter fun e =>
    !loadsGetter ctx.prog e || refGetter ctx.prog e
  let (unread, loaded) := (loads.flatMap fun e => operandLoads ctx e).foldr
    (fun slots (earlier, later) =>
      (earlier.filter (!slots.contains ·), ctx.owned.filter (fun q => slots.contains q && earlier.contains q) ++ later)) (pre, [])
  unread ++ loaded

/-- Whether a literal `e` of a call `src` releases the copies before it. The
literal that a setter assigns is built in its own turn. -/
def releasesCopies (src e : Expr) : Bool :=
  wrapLiteral e && match src with
    | .call f _ => !(operandOrder f).assigns
    | _ => true

/-- The order of last copies pending at each getter and at each literal. A
copy after a getter waits for a later one. The receiver of a getter and a
place that a later operand loads remain live. A plain read, even earlier in
the argument list, loads after the getters. Operands that have turns are
loaded by them. No copy comes before a getter that is called first. -/
def copyGroups (ctx : Ctx) (src : Expr) (args : List Expr) : List (List Place) := Id.run do
  let (order, receiver) := copyInputs ctx src
  let pending := (pendingLoads ctx order args).map fun l => (l, loadUses ctx l.expr)
  let plain := (pending.filter fun (l, _) => !l.getter && !l.copy).flatMap (·.2)
  let loads := inTurn order.turns pending
  let mut copied := receiver
  let mut out := []
  let mut remaining := loads
  for (l, slots) in loads do
    remaining := remaining.tail
    if l.first then
      out := [] :: out
      continue
    let literal := releasesCopies src l.expr
    if (l.getter || literal) && !copied.isEmpty then
      let later := (remaining.filter (!·.1.first)).flatMap (·.2)
      -- A literal or a getter can release its own last uses, including a
      -- receiver or an index that is also a source of a copy, but not what
      -- the reference that it returns points into.
      let keep := if refGetter ctx.prog l.expr then (operandLoads ctx l.expr).flatten else []
      let due := diff copied (plain ++ keep ++ later)
      copied := diff copied due
      out := due :: out
    else out := [] :: out
    if l.copy && !literal then
      let source := if l.getter then (operandLoads ctx l.expr).flatten else slots
      copied := diff copied source ++ ctx.owned.filter source.contains
  return inText order.turns out.reverse

/-- Restrict the groups before getters and literals to a call's actual
pre-call releases. Slots that are live later, borrowed or moved cannot occur.
A call without such a release, or without a getter or a literal, needs no
schedule. -/
def copyDrops (ctx : Ctx) (src : Expr) (args : List Expr) (pre : List Place) : List (List Place) :=
  if pre.isEmpty || !args.any (fun e => loadsGetter ctx.prog e || releasesCopies src e) then [] else
    (copyGroups ctx src args).map fun ps => ps.filter pre.contains

/-- A call with no pre-call releases has none to pass to a getter. -/
theorem copyDrops_nil (ctx : Ctx) (src : Expr) (args : List Expr) :
    copyDrops ctx src args [] = [] := rfl

/-- A schedule for a nested getter releases only the slots it is given. -/
theorem beforeFirst_excludes {q : Place} (prog : Program) (es : List Expr) {due : List Place}
    (h : q ∉ due) : q ∉ (beforeFirst prog es due).flatten := by
  unfold beforeFirst
  split
  · simp
  split <;> simp [h]

/-- A slot kept out of a call's pre-call drops is also kept out of its getters. -/
theorem copyDrops_excludes {q : Place} (ctx : Ctx) (src : Expr) (args : List Expr) {pre : List Place}
    (h : q ∉ pre) : q ∉ (copyDrops ctx src args pre).flatten := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  unfold copyDrops
  split <;> simp [h]

/-- What the getter of a subscript read late, whose arguments `args` are
passed as `modes` says, destroys: `pre` before it is called, `post` once it
is, the slots live while its arguments are evaluated, `live`, and the
releases due before the first getter among them, `inner`. A source that the
getter still reads is released at that read, and only independent copies
die before the first getter in its indices. -/
structure GetterPlan where
  pre : List Place
  post : List Place
  live : List Place
  inner : List (List Place)

/-- The `GetterPlan` of a getter with the arguments `args`, given the slots
live once it is read, `after`, and the releases `due` before it. -/
def getterPlan (ctx : Ctx) (args : List Expr) (modes : List Bool) (after due : List Place) :
    GetterPlan :=
  let reads := placeUses ctx args
  let early := diff due reads
  let d := opDrops ctx.owned (directArgs ctx args modes) (diff after (due.filter reads.contains))
  let inner := beforeFirst ctx.prog args early
  ⟨if inner.isEmpty then early ++ d.1 else d.1, d.2.1, d.2.2, inner⟩

/-- What the getter of the element `q[i]` of an `Int` read late
(`markLate`) destroys: `pre` once it has read its index, `early` then
`post` once it has read the element, and the slots live while its index is
evaluated, `live`. It takes the base `q` by reference and the index by
value, as a subscript read late takes its arguments; releases due before
the first getter in its index are `inner`. -/
structure ElemPlan where
  pre : List Place
  early : List Place
  post : List Place
  live : List Place
  inner : List Place

/-- The `ElemPlan` of the element `q[i]` of an `Int` read late, given the
slots live once it is read, `after`, and the releases `due` before it. What
both the indices of `q` and the index `i` read lives on: passed `mut`, the
element reads `q` again after `i` to store into it (#1582). The getter
reads its base before its index, both once every operand is evaluated, so
what the index last uses dies after what the base last uses, once the
element is read: `print(w.n[d.v])` destroys `w`, then `d` (#1592). -/
def elemPlan (ctx : Ctx) (q : Place) (i : Expr) (after due : List Place) : ElemPlan :=
  let shared := (indexUses ctx.sl q).filter (uses ctx.sl i).contains
  let k := getterPlan ctx [.place q, i] [false, true] (union after shared) due
  let s := splitPost ctx k.post
  let index := splitPost ctx (diff k.pre due)
  ⟨k.pre.filter due.contains, s.1 ++ index.1, s.2 ++ index.2, k.live, k.inner.getD 1 []⟩

/-- The element `q[i]` of an `Int` read late, its base elaborated as `b` and
its index as `r`, as `k` plans. The hidden variables of the temporaries
made in the index die once the element is read, as those of the index of
a place do, unless they are live `after` it. -/
def elemOut (ctx : Ctx) (q : Place) (i : Expr) (after : List Place) (k : ElemPlan) (b : Elaborated Place)
    (r : Elaborated Expr) : Elaborated Expr :=
  let post := k.post ++ diff (diff (tempsIn i).reverse r.dropped) after
  ⟨.withDrops (.place (.index b.out r.out)) k.pre k.early post,
    union (ctx.sl.of (.index q i)) (union b.uses (diff r.uses (tempsIn i))),
    k.pre ++ k.early ++ post ++ (b.dropped ++ r.dropped), union b.transferred r.transferred⟩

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

end MojoGrimoire.Elab
