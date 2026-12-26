import MojoGrimoire.Elab.LoopWrites
import MojoGrimoire.Elab.LiveSummary

/-!
What a `while True` assigns on every path out of it (`loopWrites`) depends only on what its
assignments assign: in two scopes that agree on them, and one place at a time (#1593).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

mutual
/-- What every path assigns is the same for two readings of an assignment that agree but perhaps on
the places of `x`, when `Q` holds or nothing assigns a place of `x`. -/
theorem pathWrites_scope {own own' : Place → List Place} {x : Name} {Q : Prop}
    (same : ∀ p, (splitPlace p).1 ≠ x ∨ Q → own p = own' p) (s : Stmt) (around failed after : Option (List Place))
    (h : Q ∨ assignsTo x s = false) : pathWrites own s around failed after = pathWrites own' s around failed after := by
  match s with
  | .assign p _ =>
    simp only [pathWrites, same p (h.symm.imp_left fun h e => by simp [assignsTo, e] at h)]
  | .ifElse _ a b =>
    have ha : Q ∨ assignsToBlock x a = false := h.imp_right fun h => (Bool.or_eq_false_iff.mp h).1
    have hb : Q ∨ assignsToBlock x b = false := h.imp_right fun h => (Bool.or_eq_false_iff.mp h).2
    simp only [pathWrites, pathWritesBlock_scope same a _ _ _ ha, pathWritesBlock_scope same b _ _ _ hb]
  | .whileLoop _ a => simp only [pathWrites, pathWritesBlock_scope same a _ _ _ h]
  | .pass | .decl .. | .refDecl .. | .expr _ | .discard _ | .print _ | .ret _
  | .drop _ | .dropIfPresent _ => simp only [pathWrites]
  | .loopExit k => cases k <;> simp only [pathWrites]
termination_by structural s

/-- `pathWrites_scope` for a block. -/
theorem pathWritesBlock_scope {own own' : Place → List Place} {x : Name} {Q : Prop}
    (same : ∀ p, (splitPlace p).1 ≠ x ∨ Q → own p = own' p) (b : List Stmt) (around failed after : Option (List Place))
    (h : Q ∨ assignsToBlock x b = false) :
      pathWritesBlock own b around failed after = pathWritesBlock own' b around failed after := by
  match b with
  | [] => simp only [pathWritesBlock]
  | s :: rest =>
    have hs : Q ∨ assignsTo x s = false := h.imp_right fun h => (Bool.or_eq_false_iff.mp h).1
    have hr : Q ∨ assignsToBlock x rest = false := h.imp_right fun h => (Bool.or_eq_false_iff.mp h).2
    simp only [pathWritesBlock, pathWritesBlock_scope same rest _ _ _ hr, pathWrites_scope same s _ _ _ hs]
termination_by structural b
end

/-- `pathWrites_scope` for the body of a `while True`. -/
theorem loopWrites_scope {own own' : Place → List Place} {x : Name} {Q : Prop}
    (same : ∀ p, (splitPlace p).1 ≠ x ∨ Q → own p = own' p) (b : List Stmt)
    (h : Q ∨ assignsToBlock x b = false) : loopWrites own b = loopWrites own' b := by
  simp only [loopWrites, pathWritesBlock_scope same b _ _ _ h]

/-- `pathWrites_scope` for a `case` and what runs when it fails. -/
theorem caseWrites_scope {own own' : Place → List Place} {x : Name} {Q : Prop}
    (same : ∀ p, (splitPlace p).1 ≠ x ∨ Q → own p = own' p) (a b : List Stmt)
    (ha : Q ∨ assignsToBlock x a = false) (hb : Q ∨ assignsToBlock x b = false) :
    caseWrites own a b = caseWrites own' a b := by
  simp only [caseWrites, pathWritesBlock_scope same a _ _ _ ha, pathWritesBlock_scope same b _ _ _ hb]

/-- Whether the paths `a` and `b` agree on the place `q` once `m` masks the first: neither leaves the loop, or
both assign `q` or not. -/
def maskAgrees (q : Place) (m : Bool) : Option (List Place) → Option (List Place) → Prop
  | none, none => True
  | some a, some b => (a.contains q && m) = b.contains q
  | _, _ => False

theorem maskAgrees_union {q : Place} {m : Bool} {x y : List Place} (h : (x.contains q && m) = y.contains q)
    {a b : Option (List Place)} (hab : maskAgrees q m a b) :
    maskAgrees q m (a.map (union x)) (b.map (union y)) := by
  match a, b with
  | none, none => trivial
  | some a, some b =>
    simp only [maskAgrees, Option.map] at *
    rw [contains_union, contains_union, ← h, ← hab, Bool.and_or_distrib_right]
  | none, some _ | some _, none => exact hab.elim

theorem maskAgrees_getD {q : Place} {m : Bool} {a b : Option (List Place)} (h : maskAgrees q m a b) :
    ((a.getD []).contains q && m) = (b.getD []).contains q := by
  match a, b with
  | none, none => simp
  | some a, some b => exact h
  | none, some _ | some _, none => exact h.elim

theorem maskAgrees_bothWays {q : Place} {m : Bool} {a a' b b' : Option (List Place)} (ha : maskAgrees q m a a')
    (hb : maskAgrees q m b b') : maskAgrees q m (bothWays a b) (bothWays a' b') := by
  have both (x y : List Place) : (x.filter y.contains).contains q = (x.contains q && y.contains q) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_filter]
  match a, a', b, b' with
  | none, none, _, _ => simpa only [bothWays] using hb
  | some _, some _, none, none => simpa only [bothWays] using ha
  | some a, some a', some b, some b' =>
    simp only [maskAgrees, bothWays] at *
    rw [both, both, ← ha, ← hb]
    cases m <;> simp
  | none, some _, _, _ | some _, none, _, _ => exact ha.elim
  | some _, some _, none, some _ | some _, some _, some _, none => exact hb.elim

mutual
/-- Two readings of an assignment that agree on the place `q`, once `m` masks the first, agree on
whether every path assigns `q`. -/
theorem pathWrites_mask {own own' : Place → List Place} {q : Place} {m : Bool}
    (same : ∀ p, ((own p).contains q && m) = (own' p).contains q) (s : Stmt) (r r' f f' l l' : Option (List Place))
    (hr : maskAgrees q m r r') (hf : maskAgrees q m f f') (h : maskAgrees q m l l') :
    maskAgrees q m (pathWrites own s r f l) (pathWrites own' s r' f' l') := by
  match s with
  | .assign p _ => simpa only [pathWrites] using maskAgrees_union (same p) h
  | .ifElse c a b =>
    have ha := pathWritesBlock_mask same a r r' f f' l l' hr hf h
    have hb := pathWritesBlock_mask same b r r' f f' l l' hr hf h
    simp only [pathWrites]
    split
    · exact ha
    · split
      · exact pathWritesBlock_mask same a _ _ _ _ _ _ hr hf hb
      · split
        · exact pathWritesBlock_mask same a _ _ _ _ _ _ hr hb h
        · exact maskAgrees_bothWays ha hb
  | .whileLoop c a =>
    have ha := pathWritesBlock_mask same a none none (some []) (some []) none none trivial (by simp [maskAgrees]) trivial
    simp only [pathWrites]
    split
    · exact maskAgrees_union (maskAgrees_getD ha) h
    · exact h
  | .ret _ | .loopExit .breakLoop => simp [pathWrites, maskAgrees]
  | .loopExit .continueLoop => simpa only [pathWrites] using hr
  | .loopExit .nextCase => simpa only [pathWrites] using hf
  | .pass | .decl .. | .refDecl .. | .expr _ | .discard _ | .print _
  | .drop _ | .dropIfPresent _ => simpa only [pathWrites] using h
termination_by structural s

/-- `pathWrites_mask` for a block. -/
theorem pathWritesBlock_mask {own own' : Place → List Place} {q : Place} {m : Bool}
    (same : ∀ p, ((own p).contains q && m) = (own' p).contains q) (b : List Stmt) (r r' f f' l l' : Option (List Place))
    (hr : maskAgrees q m r r') (hf : maskAgrees q m f f') (h : maskAgrees q m l l') :
    maskAgrees q m (pathWritesBlock own b r f l) (pathWritesBlock own' b r' f' l') := by
  match b with
  | [] => simpa only [pathWritesBlock] using h
  | s :: rest =>
    simp only [pathWritesBlock]
    exact pathWrites_mask same s _ _ _ _ _ _ hr hf (pathWritesBlock_mask same rest _ _ _ _ _ _ hr hf h)
termination_by structural b
end

/-- `pathWrites_mask` for the body of a `while True`. -/
theorem loopWrites_mask {own own' : Place → List Place} {q : Place} {m : Bool}
    (same : ∀ p, ((own p).contains q && m) = (own' p).contains q) (b : List Stmt) :
    ((loopWrites own b).contains q && m) = (loopWrites own' b).contains q :=
  maskAgrees_getD (pathWritesBlock_mask same b _ _ _ _ _ _ trivial (by simp [maskAgrees]) trivial)

/-- `pathWrites_mask` for a `case` and what runs when it fails. -/
theorem caseWrites_mask {own own' : Place → List Place} {q : Place} {m : Bool}
    (same : ∀ p, ((own p).contains q && m) = (own' p).contains q) (a b : List Stmt) :
    ((caseWrites own a b).contains q && m) = (caseWrites own' a b).contains q := by
  have leaves : maskAgrees q m (some []) (some []) := by simp [maskAgrees]
  exact maskAgrees_getD (pathWritesBlock_mask same a _ _ _ _ _ _ leaves
    (pathWritesBlock_mask same b _ _ _ _ _ _ leaves leaves leaves) leaves)

end MojoGrimoire.Elab
