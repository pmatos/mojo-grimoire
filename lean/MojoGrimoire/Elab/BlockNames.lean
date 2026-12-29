import MojoGrimoire.Elab.BlockStores

/-!
The declaring order of the body and the names that may move a slot.
For the first, each declaration hides every later occurrence of its slot.
For the second, count a declaration whenever its name occurs later,
even if it has also occurred earlier. Both orders matter.
-/

namespace MojoGrimoire.Elab.BlockPlan

open MojoGrimoire.Core MojoGrimoire.Check LiveLayers

mutual
/-- Each declaration contributes its own group of slots, before the
groups of subsequent declarations. -/
def names (tail : Layers) : Stmt → Layers
  | .ifElse _ a b => namesBlock (namesBlock tail b) a
  | .whileLoop _ body => namesBlock tail body
  | s => .step (declared s) [] tail

def namesBlock (tail : Layers) : List Stmt → Layers
  | [] => tail
  | s :: rest => names (namesBlock tail rest) s
end

mutual
theorem names_eq (tail : Layers) (s : Stmt) :
    (names tail s).list = union (declared s) tail.list := by
  cases s with
  | ifElse | whileLoop => simp only [names, namesBlock_eq, declared, union_group_places]
  | _ => simp only [names, Layers.list, diff_empty]

theorem namesBlock_eq (tail : Layers) (b : List Stmt) :
    (namesBlock tail b).list = union (declaredBlock b) tail.list := by
  cases b with
  | nil => simp only [namesBlock, declaredBlock, empty_union]
  | cons s rest => simp only [namesBlock, names_eq, namesBlock_eq tail rest, declaredBlock, union_group_places]
end

/-- The order of first declarations, followed by no other entries. -/
def locals (b : List Stmt) : Counted (List Place) :=
  (namesBlock .endList b).read empty

theorem locals_eq (b : List Stmt) : (locals b).value = declaredBlock b := by
  have he : Marks empty [] := member_empty
  simp only [locals, Layers.read_eq _ he, namesBlock_eq, Layers.list, union_empty, diff_empty]

/-- Every occurrence except the last one. The index records names of all
declarations, including those without an owned slot. -/
def repeated : List Name → Counted (OwnedIndex.Roots × List Name)
  | [] => ⟨(empty, []), 0⟩
  | x :: xs =>
    let tail := repeated xs
    let hit := member tail.value.1 (.var x)
    let added := mark tail.value.1 true [.var x]
    ⟨(added.value, if hit.value then x :: tail.value.2 else tail.value.2),
      tail.work + hit.work + added.work + 1⟩

theorem repeated_eq (xs : List Name) :
    Marks (repeated xs).value.1 (xs.map Place.var) ∧
    (repeated xs).value.2 = declaredAgain.again xs := by
  haveI : LawfulBEq Place :=
    {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  induction xs with
  | nil => exact ⟨member_empty, rfl⟩
  | cons x xs ih =>
    refine ⟨ih.1.add [.var x], ?_⟩
    have same : (xs.map Place.var).contains (.var x) = xs.contains x := by
      apply Bool.eq_iff_iff.mpr
      simp
    simp only [repeated, ih.1 (.var x), same, ih.2, declaredAgain.again]

def unpacked : Option Expr → Bool
  | some (.place p) => isUnpacked (splitPlace p).1
  | _ => false

/-- Reuse the index unless this declaration can change the order. -/
def reorder (ctx : Ctx) : Stmt → Bool
  | .decl x _ init => ctx.again.contains x || unpacked init
  | _ => false

theorem stable (ctx : Ctx) (s : Stmt) (h : reorder ctx s = false) :
    ctx.ownedAfter s = ctx.owned := by
  cases s with
  | decl x t init =>
    rw [reorder, Bool.or_eq_false_iff] at h
    simp only [Ctx.ownedAfter, h.1, Bool.not_false, ite_true]
    cases init with
    | none => rfl
    | some e =>
      cases e with
      | place p =>
        have hp : isUnpacked (splitPlace p).1 = false := h.2
        simp only [takenAfter, hp, Bool.not_false, ite_true]
      | _ => rfl
  | _ => rfl

def next (ctx : Ctx) (i : OwnedIndex) (s : Stmt) : Counted OwnedIndex :=
  if reorder ctx s then OwnedIndex.build (ctx.ownedAfter s) else ⟨i, 0⟩

theorem next_correct {ctx : Ctx} {i : OwnedIndex} (hi : i.Correct ctx.owned) (s : Stmt) :
    (next ctx i s).value.Correct (ctx.ownedAfter s) := by
  cases h : reorder ctx s
  · simpa only [next, h, Bool.false_eq_true, ite_false, stable ctx s h] using hi
  · simp only [next, h, ite_true, OwnedIndex.build_correct]

/-- Each slot is followed immediately by every occurrence of its assigned
parts. Even two equal enclosing slots each receive the whole group. -/
def withParts (i : OwnedIndex) : List Place → Counted (List Place)
  | [] => ⟨[], 0⟩
  | p :: ps =>
    let below := if i.size = 0 then ⟨[], 0⟩ else i.under [p]
    let tail := withParts i ps
    let out := Counted.prepend tail.value below.value
    ⟨p :: out.value, below.work + tail.work + out.work + 1⟩

theorem withParts_eq (sl : Slots) {i : OwnedIndex} (h : i.Correct sl.parts) (ps : List Place) :
    (withParts i ps).value = ps.flatMap fun p => p :: sl.partsIn p := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases empty : i.size = 0
    · have none : sl.parts = [] := List.length_eq_zero_iff.mp (h.1.symm.trans empty)
      simp [withParts, empty, Counted.prepend_value, ih, Slots.partsIn, none]
    · simp [withParts, empty, Counted.prepend_value, h.under, ih, Slots.partsIn]

/-- A part with no declared root dies before all the declared slots. -/
def orphans (parts slots : List Place) : Counted (List Place) :=
  if parts.isEmpty then ⟨[], 0⟩ else
    let roots := mark empty true (slots.map fun p => .var (splitPlace p).1)
    let out := Counted.filter (fun q =>
      let hit := member roots.value (.var (splitPlace q).1)
      ⟨!hit.value, hit.work⟩) parts
    ⟨out.value, slots.length + roots.work + out.work⟩

theorem orphans_eq (parts slots : List Place) :
    (orphans parts slots).value =
      parts.filter fun q => !(slots.any fun p => (splitPlace p).1 == (splitPlace q).1) := by
  haveI : LawfulBEq Place :=
    {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  unfold orphans
  split
  · next h => rw [List.isEmpty_iff.mp h]; rfl
  · simp only [Counted.filter_value, member_mark, member_empty]
    refine List.filter_congr fun p _ => ?_
    apply congrArg Bool.not
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true]

/-- The order on entering a body. The second list identifies the slots
that die with the parameters before a call's borrowed temporaries. -/
def order (sl : Slots) (params : List Place) (body : List Stmt) :
    Counted (List Place × List Place × List Name) :=
  let names := locals body
  let again := repeated (declaredNamesBlock [] body)
  let declared := union params names.value.reverse
  let parts := OwnedIndex.build sl.parts
  let own := withParts parts.value declared
  let args := withParts parts.value params
  let extra := orphans sl.parts declared
  ⟨(sl.result ++ extra.value ++ own.value, extra.value ++ args.value, again.value.2),
    names.work + again.work + parts.work + own.work + args.work + extra.work⟩

theorem order_eq (sl : Slots) (params : List Place) (body : List Stmt) :
    (order sl params body).value =
      let declared := union params (declaredBlock body).reverse
      let extra := sl.parts.filter fun q =>
        !(declared.any fun p => (splitPlace p).1 == (splitPlace q).1)
      (sl.result ++ extra ++ declared.flatMap (fun p => p :: sl.partsIn p),
        extra ++ params.flatMap (fun p => p :: sl.partsIn p), declaredAgain body) := by
  simp only [order, locals_eq, (repeated_eq _).2, declaredAgain, orphans_eq,
    withParts_eq sl (OwnedIndex.build_correct _)]

end MojoGrimoire.Elab.BlockPlan
