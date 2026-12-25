import MojoGrimoireProofs.Check.LocationReads

/-!
The check of a result that is built in the place it is assigned to only reads
the state: it finds what the arguments borrow and what the place holds, and
rejects a call that would change the one through the other.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core CallInput TypeCleanup

/-- Closes a goal that a step of the checker reads the state, by a known
lemma. -/
syntax "reads_leaf" : tactic

/-- Proves that an action of the checker reads the state from what its steps
do. What follows an `if` or a `match` is proved once for all its branches. -/
syntax "reads" : tactic
macro_rules | `(tactic| reads) => `(tactic| repeat' first
  | with_reducible exact Preserves.pure _
  | with_reducible exact Preserves.throw _
  | with_reducible exact Preserves.get
  | reads_leaf
  | with_reducible apply_assumption -exfalso
  | (extract_lets +onlyGivenNames jp
     have kept : ∀ a, ReadOnly (jp a) := by
       intro a
       dsimp -zeta -zetaHave only [jp]
       reads
     clear_value jp)
  | (extract_lets +onlyGivenNames value
     clear_value value)
  | with_reducible refine Preserves.bind ?_ fun _ => ?_
  | rw [map_eq_pure_bind]
  | split)

/-- A test of the elements of a list reads the state when each test does. -/
theorem readonly_anyM {α} (f : α → CheckM Bool) (each : ∀ a, ReadOnly (f a)) : ∀ xs : List α, ReadOnly (xs.anyM f)
  | [] => Preserves.pure _
  | a :: as => by
    rw [List.anyM]
    refine (each a).bind fun b => ?_
    cases b
    · exact readonly_anyM f each as
    · exact Preserves.pure _

/-- Choosing elements of a list reads the state when each test does. -/
theorem readonly_filterM {α} (f : α → CheckM Bool) (each : ∀ a, ReadOnly (f a)) (xs : List α) :
    ReadOnly (xs.filterM f) := by
  have go : ∀ ys acc, ReadOnly (List.filterAuxM f ys acc) := by
    intro ys
    induction ys with
    | nil => intro _; exact Preserves.pure _
    | cons y ys ih =>
      intro acc
      rw [List.filterAuxM]
      exact (each y).bind fun _ => ih _
  exact (go _ _).bind fun _ => Preserves.pure _

/-- The arguments that a call changes are found from the state. -/
theorem changedArgs_readonly (prog : Program) : (ps : List Param) → (args : List Expr) →
    ReadOnly (changedArgs prog ps args)
  | prm :: prms, a :: args => by
    rw [changedArgs]
    refine (changedArgs_readonly prog prms args).bind fun _ => ?_
    split
    · exact Preserves.pure _
    · exact (originPlaces_readonly prog _).bind fun _ => Preserves.pure _
    · exact Preserves.pure _
  | [], _ => by rw [changedArgs]; exact Preserves.pure _; all_goals (intros; contradiction)
  | _ :: _, [] => by rw [changedArgs]; exact Preserves.pure _; all_goals (intros; contradiction)

/-- The shapes of what an operand refers to are read from the state. -/
theorem refShapes_reads (prog : Program) (e : Expr) : ReadOnly (refShapes prog e) := by
  unfold refShapes
  have shapes (p : Place) : ReadOnly (placeShapesOr prog p) :=
    readonly_try (placeShapes_readonly prog p) fun _ => Preserves.pure _
  dsimp only
  split <;>
  refine (originPlaces_readonly prog _).bind fun ps => Preserves.bind (Preserves.loop _ _ _ fun p _ _ => ?_) fun _ => Preserves.pure _
  all_goals split
  all_goals first
    | exact (readonly_try (CallInput.type_readonly prog _) fun _ => Preserves.pure _).bind fun _ =>
        (Preserves.pure _).bind fun _ => (shapes _).bind fun _ => Preserves.pure _
    | exact (Preserves.pure _).bind fun _ => (shapes _).bind fun _ => Preserves.pure _

mutual
/-- What a view shows is read from the state. -/
theorem shownSteps_readonly (prog : Program) (view : Bool) (x : Name) : (e : Expr) →
    ReadOnly (shownSteps prog view x e)
  | .method p _ _ => by
    rw [shownSteps]
    split <;> exact readonly_try ((type_readonly prog p).bind fun _ => Preserves.pure _) fun _ => Preserves.pure _
  | .call f args => by
    have inner := fun os ps => argSteps_readonly prog view x os ps args
    rw [shownSteps]
    split
    · exact inner _ _
    · exact Preserves.pure _
  | .withDrops e .. => by rw [shownSteps]; exact shownSteps_readonly prog view x e
  | .int _ | .num _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .unary .. | .binary .. | .list ..
  | .listInit .. | .temp .. | .callValue .. | .funRef _ => by
    rw [shownSteps]
    · exact Preserves.pure _
    all_goals intros; contradiction

/-- So is what the arguments of a call that gives a view show. -/
theorem argSteps_readonly (prog : Program) (view : Bool) (x : Name) (os : List Name) :
    (ps : List Param) → (args : List Expr) → ReadOnly (argSteps prog view x os ps args)
  | prm :: prms, a :: args => by
    have here := shownSteps_readonly prog true x a
    rw [argSteps]
    refine (argSteps_readonly prog view x os prms args).bind fun _ => ?_
    split
    · exact Preserves.pure _
    · reads
  | [], _ => by rw [argSteps]; exact Preserves.pure _; all_goals (intros; contradiction)
  | _ :: _, [] => by rw [argSteps]; exact Preserves.pure _; all_goals (intros; contradiction)
end

/-- Whether a call gives a view is read from the state. -/
theorem givesView_readonly (prog : Program) : (e : Expr) → ReadOnly (givesView prog e)
  | .withDrops e .. => by rw [givesView]; exact givesView_readonly prog e
  | .method q _ _ => by rw [givesView]; exact (type_readonly prog q).bind fun _ => Preserves.pure _
  | .call .. => by rw [givesView]; exact Preserves.pure _
  | .int _ | .num _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .unary .. | .binary .. | .list ..
  | .listInit .. | .temp .. | .callValue .. | .funRef _ => by
    rw [givesView]
    · exact Preserves.pure _
    all_goals intros; contradiction

/-- The shapes of what an operand or the view it gives refers to are read
from the state. -/
theorem operandShapes_readonly (prog : Program) (e : Expr) : ReadOnly (operandShapes prog e) := by
  unfold operandShapes
  refine (refShapes_reads prog e).bind fun _ => (givesView_readonly prog e).bind fun _ => ?_
  split
  · exact (shownSteps_readonly prog true _ e).bind fun _ => Preserves.pure _
  · exact Preserves.pure _

/-- Whether a call can raise is read from the state. -/
theorem callCanRaise_readonly (prog : Program) : (e : Expr) → ReadOnly (callCanRaise prog e)
  | .withDrops e .. => by rw [callCanRaise]; exact callCanRaise_readonly prog e
  | .method q _ _ => by
    rw [callCanRaise]
    refine (type_readonly prog q).bind fun _ => ?_
    split <;> exact Preserves.pure _
  | .call .. => by rw [callCanRaise]; exact Preserves.pure _
  | .callValue t .. => by cases t <;> exact Preserves.pure _
  | .int _ | .num _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .unary .. | .binary .. | .list ..
  | .listInit .. | .temp .. | .funRef _ => by
    rw [callCanRaise]
    · exact Preserves.pure _
    all_goals intros; contradiction

/-- The check of a String sum's destination reads the state. -/
theorem checkStringDestination_readonly (prog : Program) (p : Place) (dest : List Shape) : (e : Expr) →
    ReadOnly (checkStringDestination prog p dest e)
  | .withDrops e .. => by rw [checkStringDestination]; exact checkStringDestination_readonly prog p dest e
  | .call f [left, right] => by
    rw [checkStringDestination]
    dsimp only
    repeat' first
      | exact Preserves.pure _
      | exact Preserves.throw _
      | exact operandShapes_readonly prog _
      | split
      | refine Preserves.bind ?_ fun _ => ?_
  | .call _ [] | .call _ [_] | .call _ (_ :: _ :: _ :: _) => Preserves.pure _
  | .int _ | .num _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .unary .. | .binary .. | .list ..
  | .listInit .. | .temp .. | .callValue .. | .funRef _ | .method .. => Preserves.pure _

macro_rules | `(tactic| reads_leaf) => `(tactic| with_reducible first
  | exact changedArgs_readonly _ _ _
  | exact operandShapes_readonly _ _
  | exact refShapes_reads _ _
  | exact placeShapes_readonly _ _
  | exact locsOf_readonly _ _
  | exact type_readonly _ _
  | exact givesView_readonly _ _
  | exact callCanRaise_readonly _ _
  | exact checkStringDestination_readonly _ _ _ _
  | (apply readonly_anyM; intro _)
  | (apply readonly_filterM; intro _)
  | (apply Preserves.loop; intro _ _ _))

/-- The check of a result built in place reads the state. -/
theorem checkConstructed_reads (prog : Program) (p : Place) (e : Expr) : ReadOnly (checkConstructed prog p e) := by
  unfold checkConstructed
  reads

end MojoGrimoire.Check
