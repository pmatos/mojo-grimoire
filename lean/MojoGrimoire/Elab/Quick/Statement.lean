import MojoGrimoire.Elab.Quick.Lists

/-!
The uses of a statement and the releases left to it (#305). Read the
groups of a whole argument list together. A declaration may already
have the uses of its value from elaboration. Keep the list in either
case, so entry liveness and destruction can share it.

A move excludes the exact slot. A release inside the statement excludes
both the exact slot and the proper parts it holds. Test these separately:
two different subscripts may have the same path.
-/

namespace MojoGrimoire.Elab.Quick

open MojoGrimoire.Core MojoGrimoire.Check

/-- A single query or a single exclusion needs no index. -/
def without (xs excluded : List Place) : Counted (List Place) :=
  if excluded.isEmpty then ⟨xs, 0⟩ else
  if xs.tail.isEmpty || excluded.tail.isEmpty then Counted.outside excluded xs else
  let index := Live.start excluded
  let kept := index.outside xs
  ⟨kept.value, index.work + kept.work⟩

theorem without_value (xs excluded : List Place) :
    (without xs excluded).value = diff xs excluded := by
  unfold without
  split
  · next h =>
    simp [List.isEmpty_iff.mp h, diff]
    exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
  · split
    · exact Counted.outside_value _ _
    · simp only [Live.outside_value, Live.start_list]

/-- Add one last group, preserving repetitions in both groups. -/
def plus (xs ys : List Place) : Counted (List Place) :=
  if ys.isEmpty then ⟨xs, 0⟩ else
  let fresh := without ys xs
  let out := Counted.prepend fresh.value xs
  ⟨out.value, fresh.work + out.work⟩

theorem plus_value (xs ys : List Place) : (plus xs ys).value = union xs ys := by
  unfold plus
  split
  · next h => simp [List.isEmpty_iff.mp h, union]
  · simp only [Counted.prepend_value, without_value, diff, union]

/-- A singleton print can use one group directly when no additional
pointees are passed. A longer list uses the expression collector. -/
def printed (sl : Slots) : List Expr → Groups
  | [e] => (reads sl e).combine (.one (sl.passed e))
  | es => readList sl es

theorem printed_list (sl : Slots) (es : List Expr) :
    (printed sl es).list = usesList sl es := by
  unfold printed
  split
  · simp [Groups.combine_list, Groups.list, reads_list, usesList, union]
  · exact readList_list _ _

/-- Binding a bare place only locates it. A discard of a variable and
a place on a line of its own also have their own rules. -/
def statementGroups (sl : Slots) : Stmt → Groups
  | .decl _ t (some e) => (reads sl e).combine (.one (sl.pointed t))
  | .refDecl _ (.place p) => .one (bindUses sl (.place p))
  | .refDecl _ e => reads sl e
  | .assign p e => (reads sl e).combine (.one (if sl.isSlot p then union (sl.above p) (sl.written e)
      else union (sl.named p) (indexUses sl p)))
  | .expr (.place p) => .one (locatedUses sl p)
  | .expr e => reads sl e
  | .discard (.place (.var x)) => .one (sl.discarded (.var x))
  | .discard e => reads sl e
  | .print args => printed sl args
  | _ => .one []

theorem statementGroups_list (sl : Slots) (s : Stmt) :
    (statementGroups sl s).list = usesStmt sl s := by
  cases s with
  | decl x t init =>
    cases init <;> simp [statementGroups, Groups.combine_list, Groups.list, reads_list,
      usesStmt, declUses, usesOpt]
  | refDecl x e => cases e <;> simp only [statementGroups, Groups.list, reads_list, usesStmt, bindUses]
  | assign p e =>
    cases h : sl.isSlot p <;>
      simp only [statementGroups, Groups.combine_list, Groups.list, reads_list,
        usesStmt, h, Bool.false_eq_true, ↓reduceIte]
  | expr e => cases e <;> simp only [statementGroups, Groups.list, reads_list, usesStmt]
  | discard e =>
    cases e with
    | place p => cases p <;> simp only [statementGroups, Groups.list, reads_list, usesStmt, discardUses]
    | _ => simp only [statementGroups, reads_list, usesStmt, discardUses]
  | print => exact printed_list _ _
  | _ => rfl

def statement (sl : Slots) (s : Stmt) := (statementGroups sl s).collect

theorem statement_value (sl : Slots) (s : Stmt) : (statement sl s).value = usesStmt sl s := by
  rw [statement, Groups.collect_value, statementGroups_list]

def statementUses (sl : Slots) (s : Stmt) := (statement sl s).value

@[csimp] theorem usesStmt_eq_statementUses : usesStmt = statementUses :=
  funext fun sl => funext fun s => (statement_value sl s).symm

/-- The terminal of a proper prefix must be a release, never just a
move. Build the prefix index only from the releases. -/
def surviving (used moved gone : List Place) : Counted (List Place) :=
  let rest := without used moved
  if gone.isEmpty then rest else
  let released := OwnedIndex.build gone
  let keep := Counted.filter (fun q =>
    let hit := released.value.contains q
    let k := OwnedIndex.countKey q
    let parent := released.value.roots.parent k.value
    ⟨!hit.value && !parent.value, hit.work + k.work + parent.work⟩) rest.value
  ⟨keep.value, rest.work + released.work + keep.work⟩

private theorem under_eq (gone : List Place) (q : Place) :
    underAny gone q = (gone.contains q || gone.any (belowPlace · q)) := by
  induction gone with
  | nil => rfl
  | cons p ps ih =>
    unfold underAny at *
    have comm : (p == q) = (q == p) :=
      Bool.eq_iff_iff.mpr ((Place.beq_iff p q).trans (eq_comm.trans (Place.beq_iff q p).symm))
    rw [List.any_cons, ih, List.contains_cons, List.any_cons, comm]
    simp only [Bool.or_assoc, Bool.or_left_comm]

theorem surviving_value (used moved gone : List Place) :
    (surviving used moved gone).value =
      (diff used (union moved gone)).filter fun q => !underAny gone q := by
  unfold surviving
  split
  · next h =>
    simp [List.isEmpty_iff.mp h, without_value, union, underAny]
    exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
  · have parent (q : Place) :
        ((OwnedIndex.build gone).value.roots.parent (OwnedIndex.key q)).value =
          gone.any (belowPlace · q) := by
      simp only [OwnedIndex.build, OwnedIndex.append_parent, OwnedIndex.Roots.parent_empty, Bool.or_false]
    simp only [Counted.filter_value, (OwnedIndex.build_correct gone).contains,
      OwnedIndex.countKey_value, parent, without_value, diff, List.filter_filter, contains_union, under_eq]
    refine List.filter_congr fun q _ => ?_
    cases moved.contains q <;> cases gone.contains q <;> rfl

/-- Add the newly defined slots only after removing old values. -/
def candidates (sl : Slots) (s : Stmt) (used gone : List Place) : Counted (List Place) :=
  let kept := surviving used (movesStmt sl s) gone
  let out := plus kept.value (defs sl s)
  ⟨out.value, kept.work + out.work⟩

theorem candidates_value (sl : Slots) (s : Stmt) (gone after : List Place) :
    diff (candidates sl s (usesStmt sl s) gone).value after = dying sl s gone after := by
  simp only [candidates, plus_value, surviving_value, dying]

def deathsAt (sl : Slots) (s : Stmt) (gone after : List Place) : List Place :=
  let used := statement sl s
  (without (candidates sl s used.value gone).value after).value

@[csimp] theorem dying_eq_deathsAt : dying = deathsAt := by
  funext sl s gone after
  simp only [deathsAt, without_value, statement_value, candidates_value]

end MojoGrimoire.Elab.Quick
