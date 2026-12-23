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

/-- The input sets a statement may use: the slots live after it, `next`,
and where each way out goes. A target stands for the
whole set, including places the statement never mentions. Substituting
these atoms before testing individual places lets `other` see every slot
of a target when a dying slot holds assigned parts (#990). -/
inductive LiveAtom.Target where
  | next
  | out (w : Way)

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

/-- Whether two formulas are the same. -/
def beq : LiveFm → LiveFm → Bool
  | .lit b, .lit c => b == c
  | .test a y n, .test a' y' n' => a.beq a' && y.beq y' && n.beq n'
  | _, _ => false

/-- Formulas that `beq` finds the same are equal. -/
theorem eq_of_beq : ∀ {f g : LiveFm}, f.beq g = true → f = g
  | .lit _, .lit _, h => by simpa [beq] using h
  | .test .., .test .., h => by
    simp only [beq, Bool.and_eq_true] at h
    rw [LiveAtom.eq_of_beq h.1.1, eq_of_beq h.1.2, eq_of_beq h.2]
  | .lit _, .test .., h | .test .., .lit _, h => by simp [beq] at h

/-- A test of `a`, or the formula that both its outcomes give. -/
def node (a : LiveAtom) (y n : LiveFm) : LiveFm := if y.beq n then y else .test a y n

/-- A `node` is a test of its fact. -/
theorem node_evalBy (v : LiveAtom → Bool) (a : LiveAtom) (y n : LiveFm) :
    (node a y n).evalBy v = if v a then y.evalBy v else n.evalBy v := by
  unfold node
  split
  · next h => rw [eq_of_beq h]; simp
  · rfl

/-- The formula once the fact `a` is known to have the value `b`. -/
def restrict (a : LiveAtom) (b : Bool) : LiveFm → LiveFm
  | .lit c => .lit c
  | .test a' y n =>
    if a'.beq a then (if b then y.restrict a b else n.restrict a b)
    else node a' (y.restrict a b) (n.restrict a b)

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
    · simp [node_evalBy, evalBy, restrict_evalBy h]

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

namespace LiveSum

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

/-- A place has no formula when it is not among the touched places. -/
theorem lookup_eq_none {l : List (Place × LiveFm)} {p : Place} :
    l.lookup p = none ↔ (l.map (·.1)).contains p = false := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    simp only [List.lookup, List.map_cons, List.contains_cons]
    by_cases e : p = k
    · subst e; simp
    · have : (p == k) = false := by simpa using e
      simp [this, ih]

/-- The formula of a place in a list whose formulas are mapped. -/
theorem lookup_map_snd (g : LiveFm → LiveFm) (q : Place) :
    ∀ l : List (Place × LiveFm), (l.map fun (p, f) => (p, g f)).lookup q = (l.lookup q).map g
  | [] => rfl
  | (k, v) :: tl => by
    simp only [List.map_cons, List.lookup]
    cases q == k
    · exact lookup_map_snd g q tl
    · rfl

/-- A place that the front of a list gives no formula has the one the rest gives it. -/
theorem lookup_append_none {l₁ : List (Place × LiveFm)} {p : Place} (h : l₁.lookup p = none)
    (l₂ : List (Place × LiveFm)) : (l₁ ++ l₂).lookup p = l₂.lookup p := by
  induction l₁ with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    simp only [List.lookup, List.cons_append] at h ⊢
    cases e : p == k
    · simp only [e] at h; exact ih h
    · simp [e] at h

/-- A place that the front of a list gives a formula has that one. -/
theorem lookup_append_some {l₁ : List (Place × LiveFm)} {p : Place} {f : LiveFm} (h : l₁.lookup p = some f)
    (l₂ : List (Place × LiveFm)) : (l₁ ++ l₂).lookup p = some f := by
  induction l₁ with
  | nil => simp at h
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    simp only [List.lookup, List.cons_append] at h ⊢
    cases e : p == k
    · simp only [e] at h; exact ih h
    · simpa [e] using h

/-- A filter on the places keeps the formula of a place that it keeps, and gives none to the others. -/
theorem lookup_filter (f : Place → Bool) (p : Place) : ∀ l : List (Place × LiveFm),
    (l.filter fun e => f e.1).lookup p = if f p then l.lookup p else none
  | [] => by simp
  | (k, v) :: tl => by
    have ih := lookup_filter f p tl
    simp only [List.filter_cons, List.lookup]
    by_cases e : p = k
    · subst e
      cases h : f p <;> simp [h, ih]
    · have : (p == k) = false := by simpa using e
      cases h : f k <;> simp [List.lookup, this, ih]

end LiveSum

end MojoGrimoire.Elab
