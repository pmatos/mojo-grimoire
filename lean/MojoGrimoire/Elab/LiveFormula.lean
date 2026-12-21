import MojoGrimoire.Elab.LiveStmt

/-!
Formulas over the slots live after a statement, for the summaries of
`MojoGrimoire.Elab.LiveSummary`. A formula tests facts about those slots:
that a place is among them, or that one of them outside a known list lies in
a given variable at a given path. Formulas are decision trees that test each
fact once on each path, so that combining them keeps them small.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- A fact about the slots live after a statement, `after`: that the place
`p` is among them, or that one of them outside `known` lies in the
variable `x` at the path `path`. -/
inductive LiveAtom where
  | mem (p : Place)
  | other (x : Name) (path : Path) (known : List Place)

/-- The input sets a statement may use: the slots live after it, where a
`break` or a `continue` goes, and where the error of a `raise` goes. A target stands for the
whole set, including places the statement never mentions. Substituting
these atoms before testing individual places lets `other` see every slot
of a target when a dying slot holds assigned parts (#990). -/
inductive LiveAtom.Target where
  | next
  | exit (k : LoopExit)
  | raised

/-- Whether two facts are the same. -/
def LiveAtom.beq : LiveAtom → LiveAtom → Bool
  | .mem p, .mem q => p == q
  | .other x a t, .other y b u => x == y && a == b && Place.beqList t u
  | _, _ => false

/-- Facts that `beq` finds the same are equal. -/
theorem LiveAtom.eq_of_beq : ∀ {a b : LiveAtom}, a.beq b = true → a = b
  | .mem p, .mem q, h => by
    simp only [LiveAtom.beq] at h
    rw [(Place.beq_iff p q).mp h]
  | .other x a t, .other y b u, h => by
    simp only [LiveAtom.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, (Place.beqList_iff t u).mp h.2]
  | .mem _, .other .., h | .other .., .mem _, h => by simp [LiveAtom.beq] at h

/-- Whether the fact holds of the slots `after`. -/
def LiveAtom.eval (after : List Place) : LiveAtom → Bool
  | .mem p => after.contains p
  | .other x a t => after.any fun d => splitPlace d == (x, a) && !t.contains d

/-- A Boolean formula over facts about the slots live after a statement: a
constant, or a test of a fact with the formula that holds when it does and
the one that holds when it does not. -/
inductive LiveFm where
  | lit (b : Bool)
  | test (a : LiveAtom) (yes no : LiveFm)

namespace LiveFm

/-- The value of the formula, given the value of each fact. -/
def evalBy (v : LiveAtom → Bool) : LiveFm → Bool
  | .lit b => b
  | .test a y n => if v a then y.evalBy v else n.evalBy v

/-- The value of the formula over the slots `after`. -/
def eval (after : List Place) (f : LiveFm) : Bool := f.evalBy (·.eval after)

/-- The formula once the fact `a` is known to have the value `b`. -/
def restrict (a : LiveAtom) (b : Bool) : LiveFm → LiveFm
  | .lit c => .lit c
  | .test a' y n =>
    if a'.beq a then (if b then y.restrict a b else n.restrict a b)
    else .test a' (y.restrict a b) (n.restrict a b)

/-- Restricting a formula to a value its fact has keeps its value. -/
theorem restrict_evalBy {v : LiveAtom → Bool} {a : LiveAtom} {b : Bool} (h : v a = b) :
    ∀ f : LiveFm, (f.restrict a b).evalBy v = f.evalBy v
  | .lit _ => rfl
  | .test a' y n => by
    simp only [restrict]
    split
    · next e =>
      rw [LiveAtom.eq_of_beq e]
      simp only [evalBy, h]
      cases b <;> simp [restrict_evalBy h]
    · simp [evalBy, restrict_evalBy h]

/-- A test of `a`, or the constant both its outcomes give. -/
def node (a : LiveAtom) (y n : LiveFm) : LiveFm :=
  match y, n with
  | .lit b, .lit c => if b == c then .lit b else .test a y n
  | _, _ => .test a y n

/-- A `node` is a test of its fact. -/
theorem node_evalBy (v : LiveAtom → Bool) (a : LiveAtom) (y n : LiveFm) :
    (node a y n).evalBy v = if v a then y.evalBy v else n.evalBy v := by
  unfold node
  split
  · next b c =>
    split
    · next e => simp at e; subst e; simp [evalBy]
    · rfl
  · rfl

/-- The formula that is `y` where `c` holds and `n` where it does not, with
each fact tested once on each path. -/
def ite : LiveFm → LiveFm → LiveFm → LiveFm
  | .lit true, y, _ => y
  | .lit false, _, n => n
  | .test a c d, y, n =>
    node a (ite c (y.restrict a true) (n.restrict a true)) (ite d (y.restrict a false) (n.restrict a false))

/-- `ite` chooses between its formulas as its condition says. -/
theorem ite_evalBy (v : LiveAtom → Bool) :
    ∀ c y n : LiveFm, (ite c y n).evalBy v = if c.evalBy v then y.evalBy v else n.evalBy v
  | .lit true, _, _ => rfl
  | .lit false, _, _ => rfl
  | .test a c d, y, n => by
    rw [ite, node_evalBy, ite_evalBy v c, ite_evalBy v d]
    simp only [evalBy]
    by_cases h : v a = true
    · simp only [h, ↓reduceIte, restrict_evalBy h]
    · have h' : v a = false := by simpa using h
      simp only [h', restrict_evalBy h', Bool.false_eq_true, ↓reduceIte]

/-- The fact `a`, its negation, conjunction, disjunction, and the disjunction of a list. -/
def atom (a : LiveAtom) : LiveFm := .test a (.lit true) (.lit false)
def neg (f : LiveFm) : LiveFm := ite f (.lit false) (.lit true)
def conj (f g : LiveFm) : LiveFm := ite f g (.lit false)
def disj (f g : LiveFm) : LiveFm := ite f (.lit true) g
def any (fs : List LiveFm) : LiveFm := fs.foldr disj (.lit false)

/-- The values of the formulas that build others. -/
@[simp] theorem lit_evalBy (v : LiveAtom → Bool) (b : Bool) : (lit b).evalBy v = b := rfl
@[simp] theorem atom_evalBy (v : LiveAtom → Bool) (a : LiveAtom) : (atom a).evalBy v = v a := by
  simp only [atom, evalBy]; cases v a <;> rfl
@[simp] theorem neg_evalBy (v : LiveAtom → Bool) (f : LiveFm) : (neg f).evalBy v = !f.evalBy v := by
  simp only [neg, ite_evalBy, evalBy]; cases f.evalBy v <;> rfl
@[simp] theorem conj_evalBy (v : LiveAtom → Bool) (f g : LiveFm) :
    (conj f g).evalBy v = (f.evalBy v && g.evalBy v) := by
  simp only [conj, ite_evalBy, evalBy]; cases f.evalBy v <;> rfl
@[simp] theorem disj_evalBy (v : LiveAtom → Bool) (f g : LiveFm) :
    (disj f g).evalBy v = (f.evalBy v || g.evalBy v) := by
  simp only [disj, ite_evalBy, evalBy]; cases f.evalBy v <;> rfl
@[simp] theorem any_evalBy (v : LiveAtom → Bool) (fs : List LiveFm) :
    (any fs).evalBy v = fs.any (·.evalBy v) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [any, List.foldr_cons] at ih ⊢; rw [disj_evalBy, ih]; simp

/-- The formula with each fact replaced by a formula. -/
def subst (σ : LiveAtom → LiveFm) : LiveFm → LiveFm
  | .lit b => .lit b
  | .test a y n => ite (σ a) (y.subst σ) (n.subst σ)

/-- A formula with its facts replaced takes the value that the replacements give them. -/
theorem subst_evalBy (σ : LiveAtom → LiveFm) (v : LiveAtom → Bool) :
    ∀ f : LiveFm, (f.subst σ).evalBy v = f.evalBy fun a => (σ a).evalBy v
  | .lit _ => rfl
  | .test a y n => by simp only [subst, ite_evalBy, evalBy, subst_evalBy σ v y, subst_evalBy σ v n]

/-- The values of the formulas that build others, over a list of slots. -/
@[simp] theorem eval_lit (A : List Place) (b : Bool) : (lit b).eval A = b := rfl
@[simp] theorem eval_atom (A : List Place) (a : LiveAtom) : (atom a).eval A = a.eval A := atom_evalBy _ _
@[simp] theorem eval_neg (A : List Place) (f : LiveFm) : (neg f).eval A = !f.eval A := neg_evalBy _ _
@[simp] theorem eval_conj (A : List Place) (f g : LiveFm) :
    (conj f g).eval A = (f.eval A && g.eval A) := conj_evalBy _ _ _
@[simp] theorem eval_disj (A : List Place) (f g : LiveFm) :
    (disj f g).eval A = (f.eval A || g.eval A) := disj_evalBy _ _ _
@[simp] theorem eval_any (A : List Place) (fs : List LiveFm) :
    (any fs).eval A = fs.any (·.eval A) := any_evalBy _ _

end LiveFm

/-- The fact that a place is live holds when it is among the slots. -/
@[simp] theorem LiveAtom.eval_mem (A : List Place) (p : Place) : (LiveAtom.mem p).eval A = A.contains p := rfl

end MojoGrimoire.Elab
