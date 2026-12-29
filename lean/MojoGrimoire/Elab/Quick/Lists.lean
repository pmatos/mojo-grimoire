import MojoGrimoire.Elab.Quick.Slots

/-!
Ordered uses and hidden variables of an expression. A use contributes once
per first group, a temporary once per occurrence. Both orders are
observable, so the two walks use different concatenations.
-/

namespace MojoGrimoire.Elab.Quick
open MojoGrimoire.Core MojoGrimoire.Check

mutual
def reads (sl : Slots) : Expr → Groups
  | .call _ es | .list _ es | .listInit _ es => readList sl es
  | .unary _ a | .withDrops a .. => reads sl a
  | .binary op a b => if shortCircuit op a then .one [] else .join (reads sl a) (reads sl b)
  | .temp x e => .join (.one (sl.named (.var x))) (reads sl e)
  | .callValue _ c es => .join (reads sl c) (readList sl es)
  | e => .one (uses sl e)

def readList (sl : Slots) : List Expr → Groups
  | [] => .one []
  | e :: es => .join (.join (reads sl e) (.one (sl.passed e))) (readList sl es)
end

mutual
theorem reads_list (sl : Slots) (e : Expr) : (reads sl e).list = uses sl e := by
  cases e <;> simp only [reads, Groups.list, reads_list, readList_list, uses]
  split <;> simp only [Groups.list, reads_list]
termination_by structural e

theorem readList_list (sl : Slots) (es : List Expr) : (readList sl es).list = usesList sl es := by
  cases es <;> simp only [readList, Groups.list, reads_list, readList_list, usesList]
termination_by structural es
end

def readSlots (sl : Slots) (e : Expr) := (reads sl e).collect.value

def readSlotsList (sl : Slots) (es : List Expr) := (readList sl es).read.value

@[csimp] theorem uses_eq_readSlots : uses = readSlots := by
  funext sl e
  simp only [readSlots, Groups.collect_value, reads_list]

@[csimp] theorem usesList_eq_readSlotsList : usesList = readSlotsList := by
  funext sl es
  simp only [readSlotsList, Groups.read_value, readList_list]

/-- Count a visit to an expression or argument cell. Concatenation
does not inspect the temporaries accumulated by either operand. -/
private def combineTemps (a b : Counted Sequence) : Counted Sequence :=
  ⟨a.value.join b.value, a.work + b.work + 1⟩

private def step (a : Counted Sequence) : Counted Sequence := ⟨a.value, a.work + 1⟩

mutual
/-- The order in which the operation fills hidden variables. -/
def temps : Expr → Counted Sequence
  | .temp x e => combineTemps (temps e) ⟨.ofList [.var x], 0⟩
  | .call _ args | .list _ args | .listInit _ args => step (tempList args)
  | .method p _ args => combineTemps (receiverTemps p) (tempList args)
  | .unary _ a | .withDrops a .. => step (temps a)
  | .binary _ a b => combineTemps (temps a) (temps b)
  | .callValue _ c args => combineTemps (temps c) (tempList args)
  | .place p | .transfer p | .copy p => step (receiverTemps p)
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => ⟨.ofList [], 1⟩

def receiverTemps : Place → Counted Sequence
  | .var _ => ⟨.ofList [], 1⟩
  | .deref _ e => step (temps e)
  | .field p _ | .index p _ | .transferred p => step (receiverTemps p)

def tempList : List Expr → Counted Sequence
  | [] => ⟨.ofList [], 0⟩
  | e :: es => combineTemps (temps e) (tempList es)
end

mutual
theorem temps_list (e : Expr) : (temps e).value.list = tempsIn e := by
  cases e <;> simp only [temps, combineTemps, step, Sequence.ofList_list, Sequence.join_list,
    temps_list, receiverTemps_list, tempList_list, tempsIn]
termination_by structural e

theorem receiverTemps_list (p : Place) : (receiverTemps p).value.list = rootTemps p := by
  cases p <;> simp only [receiverTemps, step, Sequence.ofList_list, temps_list, receiverTemps_list, rootTemps]
termination_by structural p

theorem tempList_list (es : List Expr) : (tempList es).value.list = tempsList es := by
  cases es <;> simp only [tempList, combineTemps, Sequence.ofList_list, Sequence.join_list,
    temps_list, tempList_list, tempsList]
termination_by structural es
end

def filled (e : Expr) := (temps e).value.list
def filledList (es : List Expr) := (tempList es).value.list

@[csimp] theorem tempsIn_eq_filled : tempsIn = filled := funext fun e => (temps_list e).symm
@[csimp] theorem tempsList_eq_filledList : tempsList = filledList := funext fun es => (tempList_list es).symm

end MojoGrimoire.Elab.Quick
