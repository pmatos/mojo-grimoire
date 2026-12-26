import MojoGrimoire.Elab.LoopWritesScope
import MojoGrimoire.Elab.Origins

/-!
The slots that each suffix of a block assigns on every path, found in one
pass from the end of the block (#959).

Each statement of a block reads what the rest of its block assigns on every
path (`mustWriteBlock`), in the scope after the statement. Finding it again
at each statement walks the rest of the block each time, which costs time
cubic in the length of the block. `mustStep` finds what a suffix assigns
from what the suffix after its first statement assigns: that statement's
slots joined to it (`unionInto`), or nothing after a `return`. A `ref`
binding or an array of borrowed list iterators changes the scope, since a place of the reference is no slot once
it is bound; what the rest of the block assigns is the same in both scopes
unless the rest assigns a place of that reference that was no reference
before (`assignsTo`), and only then is the rest walked again
(`mustWriteBlock_refDecl`). That walk, and the walk of the branches of an
`if`, join with `unionInto` (`mustWriteBlockJoin`). `mustStep_eq` proves
that the pass finds what `mustWriteBlock` finds.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- `union a b`, without copying `b` when it holds no slot of `a`. -/
def unionInto (a b : List Place) : List Place :=
  if a.isEmpty then b else if b.any a.contains then union a b else a ++ b

/-- `unionInto` is `union`. -/
theorem unionInto_eq (a b : List Place) : unionInto a b = union a b := by
  unfold unionInto union
  split
  · next h => simp [List.isEmpty_iff.mp h, List.filter_eq_self.mpr fun (_ : Place) _ => rfl]
  · split
    · rfl
    · next h =>
      congr 1
      refine (List.filter_eq_self.mpr fun q hq => ?_).symm
      simp only [Bool.not_eq_true, List.any_eq_false] at h
      simpa using h q hq

mutual
/-- What a statement assigns on every path is the same in two scopes with
the same assigned parts that tell the same places from slots, but perhaps
those of `x`, when `Q` holds or the statement assigns no place of `x`. -/
theorem mustWrite_scope {sl sl' : Slots} {x : Name} {Q : Prop} (parts : sl'.parts = sl.parts)
    (slot : ∀ p, (splitPlace p).1 ≠ x ∨ Q → sl'.isSlot p = sl.isSlot p) (s : Stmt)
    (h : Q ∨ assignsTo x s = false) : mustWrite sl' s = mustWrite sl s := by
  match s with
  | .assign p _ =>
    have hp : sl'.isSlot p = sl.isSlot p :=
      slot p (h.symm.imp_left fun h e => by simp [assignsTo, e] at h)
    simp only [mustWrite, hp, Slots.defines, parts]
  | .ifElse _ a b =>
    have ha : Q ∨ assignsToBlock x a = false := h.imp_right fun h => (Bool.or_eq_false_iff.mp h).1
    have hb : Q ∨ assignsToBlock x b = false := h.imp_right fun h => (Bool.or_eq_false_iff.mp h).2
    simp only [mustWrite, mustWriteBlock_scope parts slot a [] ha, mustWriteBlock_scope parts slot b [] hb,
      caseWrites_scope (own := fun p => if sl'.isSlot p then sl'.defines p else []) (own' := fun p => if sl.isSlot p then sl.defines p else [])
        (fun p hp => by simp only [slot p hp, Slots.defines, parts]) a b ha hb]
  | .whileLoop _ a =>
    simp only [mustWrite, loopWrites_scope (own := fun p => if sl'.isSlot p then sl'.defines p else [])
      (own' := fun p => if sl.isSlot p then sl.defines p else [])
      (fun p hp => by simp only [slot p hp, Slots.defines, parts]) a h]
  | .pass | .decl .. | .refDecl .. | .expr _ | .discard _ | .print _ | .ret _
  | .drop _ | .dropIfPresent _ | .loopExit _ => simp only [mustWrite]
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
    have hs : Q ∨ assignsTo x s = false := h.imp_right fun h => (Bool.or_eq_false_iff.mp h).1
    have hr : Q ∨ assignsToBlock x rest = false := h.imp_right fun h => (Bool.or_eq_false_iff.mp h).2
    cases s <;> simp only [mustWriteBlock, mustWrite_scope parts slot _ hs,
      mustWriteBlock_scope parts slot rest after hr]
termination_by structural b
end

/-- Binding the reference `x` changes no slot but those of `x`, and none
when `x` already names a reference. -/
theorem isSlot_bind (sl : Slots) (x : Name) (os : List Place) (bs : List (Name × List Origin))
    (ts : List (Name × Place)) (p : Place)
    (h : (splitPlace p).1 ≠ x ∨ (sl.aliases.lookup x).isSome = true) :
    ({ sl with aliases := (x, os) :: sl.aliases, binds := bs, targets := ts } : Slots).isSlot p =
      sl.isSlot p := by
  simp only [Slots.isSlot, Slots.isPart, List.lookup]
  by_cases e : (splitPlace p).1 = x
  · have hx : (sl.aliases.lookup x).isSome = true := h.resolve_left fun ne => ne e
    simp [e, hx]
  · have ne : ((splitPlace p).1 == x) = false := by simpa using e
    simp only [ne]

/-- What the rest of a block assigns on every path is the same before and
after binding the reference `x`, when `x` already named a reference or the
rest assigns no place of `x`. -/
theorem mustWriteBlock_refDecl (sl : Slots) (x : Name) (os : List Place) (bs : List (Name × List Origin))
    (ts : List (Name × Place)) (b : List Stmt)
    (after : List Place) (h : (sl.aliases.lookup x).isSome = true ∨ assignsToBlock x b = false) :
    mustWriteBlock { sl with aliases := (x, os) :: sl.aliases, binds := bs, targets := ts } b after =
      mustWriteBlock sl b after :=
  mustWriteBlock_scope (sl := sl)
    (sl' := { sl with aliases := (x, os) :: sl.aliases, binds := bs, targets := ts }) rfl
    (isSlot_bind sl x os bs ts) b after h

/-- What a block assigns on every path does not depend on what the pointers in scope may point to
(`Slots.reach`), nor on which variables hold a value. -/
theorem mustWriteBlock_reach (prog : Program) (sl : Slots) (s : Stmt) (types new env : List (Name × Ty)) (b : List Stmt) (after : List Place) :
    mustWriteBlock ((Slots.past prog types new sl s).reach env) b after = mustWriteBlock sl b after := by
  have look (f : Name × List Place → List Place) (x : Name) (l : List (Name × List Place)) :
      ((l.map fun p => (p.1, f p)).lookup x).isSome = (l.lookup x).isSome := by
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.map_cons, List.lookup]; split <;> simp_all
  have slot (l : List (Name × List Place)) (p : Place)
      (h : (l.lookup (splitPlace p).1).isSome = (sl.aliases.lookup (splitPlace p).1).isSome) (g : Thunk (List Name)) (n k : List Name) :
      ({ sl with aliases := l, unvalued := g, anywhere := n, looked := k } : Slots).isSlot p = sl.isSlot p := by
    simp only [Slots.isSlot, Slots.isPart, h]
  refine mustWriteBlock_scope (x := "") (Q := True) ?_ (fun p _ => ?_) b after (.inl trivial)
  · rfl
  · refine slot _ p ?_ _ _ _
    split
    · rfl
    · exact look (fun q => if (anyHolders new ++ sl.anywhere).contains q.1 then _ else q.2) _ _

mutual
/-- `mustWrite`, joining with `unionInto`. -/
def mustWriteJoin (sl : Slots) : Stmt → List Place
  | .assign p _ => if sl.isSlot p then sl.defines p else []
  | .ifElse c a b =>
    let yes := mustWriteBlockJoin sl a []
    if c == .call "$try" [] || c == .bool true then yes
    else if c == .call "$finally" [] || c == .call "$success" [] || c == .call "$leaving" [] then
      unionInto yes (mustWriteBlockJoin sl b [])
    else if c == casesHead then caseWrites (fun p => if sl.isSlot p then sl.defines p else []) a b
    else yes.filter (mustWriteBlockJoin sl b []).contains
  | .whileLoop c a => if c == .bool true then loopWrites (fun p => if sl.isSlot p then sl.defines p else []) a else []
  | _ => []

/-- `mustWriteBlock`, joining with `unionInto`. -/
def mustWriteBlockJoin (sl : Slots) : List Stmt → List Place → List Place
  | [], after => after
  | .ret _ :: _, _ => []
  | s :: rest, after => unionInto (mustWriteJoin sl s) (mustWriteBlockJoin sl rest after)
end

mutual
/-- `mustWriteJoin` is `mustWrite`. -/
theorem mustWriteJoin_eq (sl : Slots) (s : Stmt) : mustWriteJoin sl s = mustWrite sl s := by
  match s with
  | .ifElse _ a b => simp only [mustWriteJoin, mustWrite, mustWriteBlockJoin_eq sl a, mustWriteBlockJoin_eq sl b,
      unionInto_eq]
  | .assign .. | .pass | .decl .. | .refDecl .. | .expr _ | .discard _ | .print _ | .whileLoop .. | .ret _
  | .drop _ | .dropIfPresent _ | .loopExit _ => simp only [mustWriteJoin, mustWrite]
termination_by structural s

/-- `mustWriteBlockJoin` is `mustWriteBlock`. -/
theorem mustWriteBlockJoin_eq (sl : Slots) (b : List Stmt) (after : List Place) :
    mustWriteBlockJoin sl b after = mustWriteBlock sl b after := by
  match b with
  | [] => simp only [mustWriteBlockJoin, mustWriteBlock]
  | s :: rest =>
    cases s <;> simp only [mustWriteBlockJoin, mustWriteBlock, unionInto_eq, mustWriteJoin_eq,
      mustWriteBlockJoin_eq sl rest after]
termination_by structural b
end

/-- What the block `s :: rest` assigns on every path in the scope `sl`,
given `must`, what `rest` assigns in the scope after `s`, and `after`, the
slots every path reaches when it leaves the block. Only a reference,
an array of borrowed iterators or a pointer that the rest assigns needs a second
walk of the rest. Then each other binding
of a name that names no reference yet scans the rest for an assignment to
it (`assignsToBlock`). -/
def mustStep (sl : Slots) (s : Stmt) (rest : List Stmt) (must after : List Place) : List Place :=
  match s with
  | .ret _ => []
  | .decl x t _ =>
    if iteratorArray t || holdsPointer t then
      let x := aliasName x t
      if (sl.aliases.lookup x).isSome || !assignsToBlock x rest then must
      else mustWriteBlockJoin sl rest after
    else must
  | .refDecl x _ =>
    if (sl.aliases.lookup x).isSome || !assignsToBlock x rest then must
    else mustWriteBlockJoin sl rest after
  | s => unionInto (mustWriteJoin sl s) must

/-- *Theorem: one pass finds what each suffix assigns.* `mustStep`, given
what the rest of the block assigns in the scope after `s`, finds what the
block assigns in the scope before it. -/
theorem mustStep_eq (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (rest : List Stmt)
    (after : List Place) :
    mustStep sl s rest (mustWriteBlock (scopeAfter prog sl env s).1 rest after) after =
      mustWriteBlock sl (s :: rest) after := by
  have keep : ∀ l : List Place, l.filter (fun _ => true) = l := fun _ =>
    List.filter_eq_self.mpr fun _ _ => rfl
  cases s with
  | ret _ => simp only [mustStep, mustWriteBlock]
  | decl x t init =>
    simp only [mustStep, scopeAfter, mustWriteBlock_reach, mustWriteBlock, mustWrite, union, List.nil_append,
      List.contains_nil, Bool.not_false, keep, mustWriteBlockJoin_eq]
    split
    · split
      · next h =>
        simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
        exact mustWriteBlock_refDecl sl (aliasName x t) _ _ _ rest after h
      · rfl
    · rfl
  | refDecl x e =>
    simp only [mustStep, scopeAfter, mustWriteBlock_reach, mustWriteBlock, mustWrite, union, List.nil_append,
      List.contains_nil, Bool.not_false, keep, mustWriteBlockJoin_eq]
    split
    · next h =>
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      exact mustWriteBlock_refDecl sl x _ _ _ rest after h
    · rfl
  | _ => simp only [mustStep, scopeAfter, mustWriteBlock_reach, mustWriteBlock, unionInto_eq, mustWriteJoin_eq]

end MojoGrimoire.Elab
