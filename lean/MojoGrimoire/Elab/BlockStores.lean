import MojoGrimoire.Elab.BlockOperands

/-!
Select only owned occurrences that can die at a statement. For a store
to a variable, even a variable bound by reference, the target has no
indices to evaluate or write back. Supply the live inputs to the value
and the store as membership queries, retaining the ordered input on
demand. A store can still split the deaths on either side of the copy.
-/

namespace MojoGrimoire.Elab.BlockPlan

open MojoGrimoire.Core MojoGrimoire.Check LiveLayers

variable {i : OwnedIndex} {ctx : Ctx} {a : Input} {ps : List Place}

/-- The slots a reference result keeps until the statement reads it. -/
def kept (ctx : Ctx) (i : OwnedIndex) : Expr → Counted (List Place)
  | e@(.call ..) | e@(.method ..) => i.select (locSlots ctx.prog ctx.sl ctx.env e)
  | _ => ⟨[], 0⟩

theorem kept_eq (hi : i.Correct ctx.owned) (e : Expr) :
    (kept ctx i e).value = keptSlots ctx e := by
  cases e with
  | call | method => exact hi.select _
  | _ => rfl

/-- Within each group, retain every occurrence in destruction order. -/
def groups (i : OwnedIndex) (guarded : Place → Bool) :
    List (List Place) → List Place → Counted (List Stmt)
  | [], d => i.drops d guarded
  | ks :: rest, d =>
    let holds (q : Place) := Counted.any (fun k => ⟨k == q || belowPlace q k, 0⟩) ks
    let late := Counted.filter holds d
    let early := Counted.filter (fun q =>
      let hit := holds q
      ⟨!hit.value, hit.work⟩) d
    let first := groups i guarded rest early.value
    let last := i.drops late.value guarded
    let out := Counted.prepend last.value first.value
    ⟨out.value, late.work + early.work + first.work + last.work + out.work + 1⟩

theorem groups_eq {owned : List Place} (hi : i.Correct owned) (guarded : Place → Bool)
    (ks : List (List Place)) (d : List Place) :
    (groups i guarded ks d).value = dropGroups owned guarded ks d := by
  induction ks generalizing d with
  | nil => exact hi.drops d guarded
  | cons k ks ih =>
    simp only [groups, Counted.prepend_value, ih, hi.drops, Counted.filter_value,
      Counted.any_value, dropGroups]

def release (i : OwnedIndex) (ks : List (List Place)) (d : List Place)
    (guarded : Place → Bool) : Counted (List Stmt) :=
  let slots := i.select d
  let roots := OwnedIndex.outer slots.value
  let out := groups i guarded ks roots.value
  ⟨out.value, slots.work + roots.work + out.work⟩

theorem release_eq (hi : i.Correct ctx.owned) (ks : List (List Place)) (d : List Place)
    (guarded : Place → Bool) :
    (release i ks d guarded).value = dropsAfter ctx ks d guarded := by
  simp only [release, groups_eq hi, OwnedIndex.outer_value, hi.select, dropsAfter]

/-- With no assigned parts, declarations and assignments to variables
define no proper part that could stay in a live variable. -/
def ending (sl : Slots) (s : Stmt) (a : Input) (used gone : List Place) : Counted (List Place) :=
  let d := Quick.candidates sl s used gone
  let out := a.minus d.value
  ⟨out.value, d.work + out.work⟩

theorem ending_eq (ha : a.Correct ps) (sl : Slots) (s : Stmt) (gone : List Place) :
    (ending sl s a (usesStmt sl s) gone).value = dying sl s gone ps := by
  simp only [ending, ha.minus_eq, Quick.candidates_value]

/-- Read the continuation without killed slots, then with new slots.
An ordinary expression can ask for the ordered list instead. -/
def Input.update (a : Input) (killed added : List Place) : Input :=
  ⟨fun p =>
    let before := a.has p
    let kill := Counted.contains killed p
    let new := Counted.contains added p
    ⟨before.value && !kill.value || new.value, before.work + kill.work + new.work⟩,
   fun _ =>
    let before := a.read ()
    let kept := Counted.outside killed before.value
    let fresh := Counted.outside kept.value added
    let out := Counted.prepend fresh.value kept.value
    ⟨out.value, before.work + kept.work + fresh.work + out.work⟩⟩

theorem Input.Correct.update_eq (ha : a.Correct ps) (killed added : List Place) :
    (a.update killed added).Correct (union (diff ps killed) added) := by
  constructor
  · intro p
    simp only [Input.update, ha.1 p, Counted.contains_value, contains_union, contains_diff]
  · simp only [Input.update, ha.2, Counted.prepend_value, Counted.outside_value, diff, union]

/-- What the store must destroy before writing includes only values the
right hand side actually uses. -/
def before (i : OwnedIndex) (live : Input) (used moved gone : List Place) : Counted (List Place) :=
  let dead := live.minus used
  let unconsumed := Quick.without dead.value gone
  let unmoved := Quick.without unconsumed.value moved
  let out := i.select unmoved.value
  ⟨out.value, dead.work + unconsumed.work + unmoved.work + out.work⟩

theorem before_eq {owned : List Place} (hi : i.Correct owned) (ha : a.Correct ps)
    (used moved gone : List Place) :
    (before i a used moved gone).value =
      owned.filter (diff used (union moved (union gone ps))).contains := by
  simp only [before, hi.select, ha.minus_eq, Quick.without_value, diff, List.filter_filter,
    contains_union]
  have h : (fun p => !moved.contains p && (!gone.contains p && !ps.contains p)) =
      fun p => !(moved.contains p || (gone.contains p || ps.contains p)) := by
    funext p
    cases moved.contains p <;> cases gone.contains p <;> cases ps.contains p <;> rfl
  rw [h]

/-- A store through an alias waits for the places read by the operation
and the places the result may point into. It never replaces a whole slot.
Use the alias already known in this scope to select that case. -/
def splitVariable (ctx : Ctx) (x : Name) (e out : Expr) (dead : List Place) : Option (List Place) :=
  if (ctx.sl.alias x).isSome then
    let located := locSlots ctx.prog ctx.sl ctx.env e
    let raising := raisesAtTop ctx.prog (placeTyOf ctx.prog ctx.env) e
    if raising && located.isEmpty ||
        (ctx.sl.of (.var x)).any (union (topDirect ctx e) located).contains then some dead else none
  else storeSplit ctx (.var x) e out dead

theorem splitVariable_eq (ctx : Ctx) (x : Name) (e out : Expr) (dead : List Place) :
    splitVariable ctx x e out dead = storeSplit ctx (.var x) e out dead := by
  unfold splitVariable
  split
  · next h =>
    rw [Slots.alias_eq] at h
    cases hx : ctx.sl.aliases.lookup x with
    | none => rw [hx] at h; contradiction
    | some os => simp only [storeSplit, Slots.isSlot, splitPlace, hx, Option.isSome_some,
        Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl

/-- A store to a variable with no assigned parts in scope. Retain the
ordinary overlap, error, copy and conditional destruction decisions. -/
def store (ctx : Ctx) (i : OwnedIndex) (a : Input) (x : Name) (e : Expr) : Counted (List Stmt) :=
  let p := Place.var x
  let sl := ctx.sl
  let target := if sl.isSlot p then sl.above p else sl.named p
  let live := a.update (if sl.isSlot p then sl.defines p else []) target
  let rhs := value (ctx.stored (copiesLast ctx p e) e) i (live.update [] (oldKept ctx p e)) true e
  let result := rhs.value
  let gone := result.dropped ++ consumedIn ctx e
  let out := dropsLast (if replacesField ctx p e then [p] else []) (buildInPlace ctx p e result.out)
  let dead := ending sl (.assign p e) a (usesStmt sl (.assign p e)) gone
  let d := before i live result.uses (moves sl e) gone
  let guarded := (partlyMoved ctx (.assign p e)).contains
  let ty := sl.typeAt ctx.env x
  let stored := ty.any (byValueIn ctx.prog)
  let hold := kept ctx i e
  let returned := if ty.any isPointer then [] else hold.value
  let read := if isPlace e then storedSlots ctx e else hold.value
  let ks := if stored then [p :: target, read] else [p :: target ++ returned]
  let through := (sl.alias x).isSome || readsPointee ctx e
  let work := rhs.work + dead.work + d.work + hold.work
  match (splitVariable ctx x e result.out d.value).map fun pre =>
      if through then pre.filter fun r => !dead.value.any (belowPlace · r)
      else if mayRefer ctx p e && !copiesLast ctx p e then pre else diff pre (locSlots ctx.prog sl ctx.env e) with
  | none =>
    let r := release i (if stored || !returned.isEmpty then ks else []) dead.value guarded
    ⟨.assign p out :: r.value, work + r.work⟩
  | some pre =>
    let r := release i ks (dead.value.filter fun q => q == p || !underAny pre q)
      fun q => q != p && guarded q
    ⟨.assign p (beforeStore through out pre) :: r.value, work + r.work⟩

theorem union_empty (xs : List Place) : union xs [] = xs := by simp [union]
theorem empty_union (xs : List Place) : union [] xs = xs := by simp [union]
theorem diff_empty (xs : List Place) : diff xs [] = xs := by simp [diff]

theorem store_no_parts (sl : Slots) (h : sl.parts = []) (x : Name) (e : Expr) (mw ps : List Place) :
    retained sl mw ps (.assign (.var x) e) = [] := by
  simp only [retained, defs]
  split <;> simp [Slots.defines, h, splitPlace]

set_option maxHeartbeats 800000 in
theorem store_eq (hi : i.Correct ctx.owned) (ha : a.Correct ps) (h : ctx.sl.parts = [])
    (x : Name) (e : Expr) :
    (store ctx i a x e).value = elabAssign ctx (.var x) e ps := by
  have read : (if isPlace e then storedSlots ctx e else keptSlots ctx e) = storedSlots ctx e := by
    cases e <;> rfl
  have cond (b : Bool) : (if b then ([] : List Place) else []) = [] := by cases b <;> rfl
  have cut (xs : List Place) : diff [] xs = [] := rfl
  have clean (xs : List Place) : xs.filter (fun r => !underAny [] r) = xs := by
    simp [underAny]
  simp only [store, splitVariable_eq, Slots.typeAt_eq, Slots.alias_eq, placeTyOf, elabAssign,
    elabAssignWith, before_eq hi (ha.update_eq _ _),
    value_eq (ctx := ctx.stored _ _) hi ((ha.update_eq _ _).update_eq _ _), ending_eq ha,
    kept_eq hi, read, store_no_parts _ h, Slots.partsUnder, h, List.filter_nil, cond,
    lateIndexSlots, List.flatten_nil, List.zipWith_nil_left, indexTemps, List.reverse_nil,
    elabPlace, elabPlaceSum, splitPlace.indexed, Bool.false_and, Bool.not_false, Bool.true_or,
    ite_true, Bool.false_eq_true, ite_false, consumedIndex, placeDrops, List.append_nil,
    writeTarget, cut, clean, List.drop_nil, List.take_nil,
    List.singleton_append, union_empty, empty_union, diff_empty, List.isEmpty_nil, splitPlace]
  split <;> rename_i choice <;> rw [choice] <;> simp only [release_eq (ctx := ctx) hi] <;> rfl

end MojoGrimoire.Elab.BlockPlan
