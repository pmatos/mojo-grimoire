import MojoGrimoire.Core.Equality
import MojoGrimoire.Check.Ownership
import MojoGrimoire.Elab.LoadUses

/-!
A call's by-value releases at the copies that precede a late getter
(#258). The operation already knows which slots die at load (`opDrops`).
Only the time of those releases changes: a getter can release them before
it runs, after the values are copied. The schedule has one entry per
operand. An empty schedule releases nothing early.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- An operand whose load calls a getter, including a getter in a
literal, or one that fills a named temporary. -/
def loadsGetter (prog : Program) : Expr → Bool
  | .list _ es => es.any (loadsGetter prog)
  | .temp _ e => loadsGetter prog e
  | e => isGetter prog e

/-- Carry releases to the first getter that runs, through the arguments
of a getter and the elements of a literal. When there is none the getter
itself releases them. -/
def beforeFirst (prog : Program) (es : List Expr) (due : List Place) : List (List Place) :=
  if due.isEmpty then [] else
  match es.findIdx? (loadsGetter prog) with
  | some i => List.replicate i [] ++ [due]
  | none => []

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
      (.arguments sig.params false, if copy then ctx.sl.of p else [])
    | none => (.getters, [])
  | _ => (.getters, [])

/-- The order of last copies pending at each getter. A copy after a
getter waits for a later getter. The receiver of a getter and a place
that a later operand loads remain live. A plain read, even earlier in
the argument list, loads after the getters. The operands of a reflected
operator are loaded from the right. -/
def copyGroups (ctx : Ctx) (src : Expr) (args : List Expr) : List (List Place) := Id.run do
  let (order, receiver) := copyInputs ctx src
  let pending := args.zipIdx.map fun (e, i) =>
    let getter := loadsGetter ctx.prog e
    let copy := !getter && (order.rank ctx.prog i e == 1 || wrapLiteral e) && !(e matches .transfer _)
    (getter, copy, loadUses ctx e)
  let ordinary := pending.filter (fun (g, c, _) => !g && !c) |>.flatMap (·.2.2)
  let loads := if order.isReflected then (pending.zip args).reverse else pending.zip args
  let mut copied := receiver
  let mut out := []
  let mut remaining := loads.map (·.1)
  for ((getter, copy, slots), e) in loads do
    remaining := remaining.tail
    if copy then copied := diff copied slots ++ slots
    if getter && !copied.isEmpty then
      let later := remaining.flatMap (·.2.2)
      -- A getter read by value can release its own last uses, including
      -- a receiver or an index that is also a source of a copy.
      let keep := if lateValue ctx.prog e then [] else slots
      let due := diff copied (ordinary ++ keep ++ later)
      copied := diff copied due
      out := due :: out
    else out := [] :: out
  return if order.isReflected then out else out.reverse

/-- Restrict the groups before getters to a call's actual pre-call
releases. Slots that are live later, borrowed or moved cannot occur.
A call without such a release or without a getter needs no schedule. -/
def copyDrops (ctx : Ctx) (src : Expr) (args : List Expr) (pre : List Place) : List (List Place) :=
  if pre.isEmpty || !args.any (loadsGetter ctx.prog) then [] else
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

end MojoGrimoire.Elab
