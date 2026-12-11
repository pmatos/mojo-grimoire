import MojoGrimoire.Elab.Origins

/-!
The slots that each suffix of a block assigns on every path, found in one
pass from the end of the block (#959).

Each statement of a block reads what the rest of its block assigns on every
path (`mustWriteBlock`), in the scope after the statement. Finding it again
at each statement walks the rest of the block each time, which costs time
cubic in the length of the block. `mustStep` finds it for a statement from
what the statement after it read: the statement's own slots joined to them
(`unionInto`), or nothing after a `return`. A `ref` binding changes the
scope, since a place of the reference is no slot once it is bound; what
the rest of the block assigns is the same in both scopes unless the rest
assigns a place of that reference that was no reference before
(`assignsTo`), and only then is the rest walked again
(`mustWriteBlock_refDecl`). `mustStep_eq` proves that the pass finds what
`mustWriteBlock` finds.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Keeping every slot keeps the list. -/
theorem filter_keep (l : List Place) : l.filter (fun _ => true) = l :=
  List.filter_eq_self.mpr fun _ _ => rfl

/-- `union a b`, without copying `b` when it holds no slot of `a`. -/
def unionInto (a b : List Place) : List Place :=
  if a.isEmpty then b else if b.any a.contains then union a b else a ++ b

/-- `unionInto` is `union`. -/
theorem unionInto_eq (a b : List Place) : unionInto a b = union a b := by
  unfold unionInto union
  split
  · next h => simp [List.isEmpty_iff.mp h, filter_keep]
  · split
    · rfl
    · next h =>
      congr 1
      refine (List.filter_eq_self.mpr fun q hq => ?_).symm
      simp only [Bool.not_eq_true, List.any_eq_false] at h
      simpa using h q hq

mutual
/-- Whether the statement `s` assigns a place of the variable `x` where
`mustWrite` looks for its assignments: at its top or in the branches of
an `if`. -/
def assignsTo (x : Name) : Stmt → Bool
  | .assign p _ => (splitPlace p).1 == x
  | .ifElse _ a b => assignsToBlock x a || assignsToBlock x b
  | _ => false

/-- Whether a statement of the block `b` assigns a place of `x` (`assignsTo`). -/
def assignsToBlock (x : Name) : List Stmt → Bool
  | [] => false
  | s :: rest => assignsTo x s || assignsToBlock x rest
end

mutual
/-- What a statement assigns on every path is the same in two scopes with
the same assigned parts that tell the same places from slots, but perhaps
those of `x`, when `Q` holds or the statement assigns no place of `x`. -/
theorem mustWrite_scope {sl sl' : Slots} {x : Name} {Q : Prop} (parts : sl'.parts = sl.parts)
    (slot : ∀ p, (splitPlace p).1 ≠ x ∨ Q → sl'.isSlot p = sl.isSlot p) (s : Stmt)
    (h : Q ∨ assignsTo x s = false) : mustWrite sl' s = mustWrite sl s := by
  match s with
  | .assign p _ =>
    have hp : sl'.isSlot p = sl.isSlot p := slot p (by
      rcases h with q | h
      · exact .inr q
      · exact .inl fun e => by simp [assignsTo, e] at h)
    simp only [mustWrite, hp, Slots.defines, parts]
  | .ifElse _ a b =>
    have ha : Q ∨ assignsToBlock x a = false := by
      rcases h with q | h
      · exact .inl q
      · simp only [assignsTo, Bool.or_eq_false_iff] at h; exact .inr h.1
    have hb : Q ∨ assignsToBlock x b = false := by
      rcases h with q | h
      · exact .inl q
      · simp only [assignsTo, Bool.or_eq_false_iff] at h; exact .inr h.2
    simp only [mustWrite, mustWriteBlock_scope parts slot a [] ha, mustWriteBlock_scope parts slot b [] hb]
  | .pass | .decl .. | .refDecl .. | .expr _ | .discard _ | .print _ | .whileLoop .. | .ret _
  | .drop _ | .dropIfPresent _ => simp only [mustWrite]
termination_by structural s

/-- What a block assigns on every path is the same in both scopes
(`mustWrite_scope`). -/
theorem mustWriteBlock_scope {sl sl' : Slots} {x : Name} {Q : Prop} (parts : sl'.parts = sl.parts)
    (slot : ∀ p, (splitPlace p).1 ≠ x ∨ Q → sl'.isSlot p = sl.isSlot p) (b : List Stmt)
    (after : List Place) (h : Q ∨ assignsToBlock x b = false) :
    mustWriteBlock sl' b after = mustWriteBlock sl b after := by
  match b with
  | [] => simp only [mustWriteBlock]
  | s :: rest =>
    have hs : Q ∨ assignsTo x s = false := by
      rcases h with q | h
      · exact .inl q
      · simp only [assignsToBlock, Bool.or_eq_false_iff] at h; exact .inr h.1
    have hr : Q ∨ assignsToBlock x rest = false := by
      rcases h with q | h
      · exact .inl q
      · simp only [assignsToBlock, Bool.or_eq_false_iff] at h; exact .inr h.2
    cases s <;> simp only [mustWriteBlock, mustWrite_scope parts slot _ hs,
      mustWriteBlock_scope parts slot rest after hr]
termination_by structural b
end

/-- Binding the reference `x` changes no slot but those of `x`, and none
when `x` already names a reference. -/
theorem isSlot_bind (sl : Slots) (x : Name) (os : List Place) (bs : List (Name × List Place)) (p : Place)
    (h : (splitPlace p).1 ≠ x ∨ (sl.aliases.lookup x).isSome = true) :
    ({ sl with aliases := (x, os) :: sl.aliases, binds := bs } : Slots).isSlot p = sl.isSlot p := by
  simp only [Slots.isSlot, Slots.isPart, List.lookup]
  by_cases e : (splitPlace p).1 = x
  · have hx : (sl.aliases.lookup x).isSome = true := h.resolve_left fun ne => ne e
    simp [e, hx]
  · have ne : ((splitPlace p).1 == x) = false := by simpa using e
    simp only [ne]

/-- What the rest of a block assigns on every path is the same before and
after binding the reference `x`, when `x` already named a reference or the
rest assigns no place of `x`. -/
theorem mustWriteBlock_refDecl (sl : Slots) (x : Name) (os : List Place) (bs : List (Name × List Place))
    (b : List Stmt)
    (after : List Place) (h : (sl.aliases.lookup x).isSome = true ∨ assignsToBlock x b = false) :
    mustWriteBlock { sl with aliases := (x, os) :: sl.aliases, binds := bs } b after =
      mustWriteBlock sl b after :=
  mustWriteBlock_scope (sl := sl) (sl' := { sl with aliases := (x, os) :: sl.aliases, binds := bs }) rfl
    (isSlot_bind sl x os bs) b after h

/-- What the block `s :: rest` assigns on every path in the scope `sl`,
given `must`, what `rest` assigns in the scope after `s`, and `after`, the
slots every path reaches when it leaves the block. Only a `ref` binding
whose reference the rest assigns walks the rest again. -/
def mustStep (sl : Slots) (s : Stmt) (rest : List Stmt) (must after : List Place) : List Place :=
  match s with
  | .ret _ => []
  | .refDecl x _ =>
    if (sl.aliases.lookup x).isSome || !assignsToBlock x rest then must
    else mustWriteBlock sl rest after
  | s => unionInto (mustWrite sl s) must

/-- *Theorem: one pass finds what each suffix assigns.* `mustStep`, given
what the rest of the block assigns in the scope after `s`, finds what the
block assigns in the scope before it. -/
theorem mustStep_eq (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (rest : List Stmt)
    (after : List Place) :
    mustStep sl s rest (mustWriteBlock (scopeAfter prog sl env s).1 rest after) after =
      mustWriteBlock sl (s :: rest) after := by
  cases s with
  | ret _ => simp only [mustStep, mustWriteBlock]
  | refDecl x e =>
    simp only [mustStep, scopeAfter, mustWriteBlock, mustWrite, union, List.nil_append,
      List.contains_nil, Bool.not_false, filter_keep]
    split
    · next h =>
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      exact mustWriteBlock_refDecl sl x _ _ rest after h
    · rfl
  | _ => simp only [mustStep, scopeAfter, mustWriteBlock, unionInto_eq]

end MojoGrimoire.Elab
