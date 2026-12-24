import MojoGrimoireProofs.Soundness.ScalarJoin

/-!
Scalar assignments do not move values out of a variable. Checking both
branches therefore tracks the set of old variables that may have been
written, independently of the values taken by their conditions. This
fact closes the initialization invariant after the second loop check.
A branch or loop body that always returns contributes no write to the
code after it, and the checker drops its state at the join.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Whether control can reach the end of a statement: every path through a
`return` leaves the body instead. A branch that a literal condition rules
out takes no part, and `while True` ends only by a `return`. -/
def falls : Stmt → Bool
  | .ret _ => false
  | .ifElse c a b => (canTake c true && fallsBlock a) || (canTake c false && fallsBlock b)
  | .whileLoop c _ => canTake c false
  | _ => true

/-- Whether control can reach the end of a block. -/
def fallsBlock : List Stmt → Bool
  | [] => true
  | st :: tail => falls st && fallsBlock tail
end

mutual
/-- Whether a scalar statement can write an existing local of the given
name on a path that reaches its end. An assignment to a reference among
`R` writes through it, and leaves the reference itself as it was. -/
def scalarWrites (R : List Name) (x : Name) : Stmt → Bool
  | .assign (.var y) _ => x == y && !R.contains y
  | .ifElse c a b => (canTake c true && fallsBlock a && scalarWritesBlock R x a) ||
      (canTake c false && fallsBlock b && scalarWritesBlock R x b)
  | .whileLoop c body => canTake c true && fallsBlock body && scalarWritesBlock R x body
  | _ => false

/-- A scalar block may write a local when one of its statements may write it. -/
def scalarWritesBlock (R : List Name) (x : Name) : List Stmt → Bool
  | [] => false
  | st :: tail => scalarWrites R x st || scalarWritesBlock R x tail
end

/-- Effect on an existing scalar: assignments keep initialized values
initialized, and a cell can still be definitely empty only when the
incoming cell was so and the construct contains no assignment to it. -/
structure ScalarChange (writes : Name → Bool) (before after : VarState) : Prop where
  layout : scalarLayout before = scalarLayout after
  full : initialized before.uninit [] = true → initialized after.uninit [] = true
  empty : initialized after.held [] = (initialized before.held [] && !writes before.name)

/-- Effects on an already aligned outer scope, in its binding order. -/
inductive ScalarChanges (writes : Name → Bool) : List VarState → List VarState → Prop where
  | nil : ScalarChanges writes [] []
  | cons {old new before after} (head : ScalarChange writes old new)
      (rest : ScalarChanges writes before after) : ScalarChanges writes (old :: before) (new :: after)

/-- All original variables retain their layout in the same order. -/
theorem ScalarChanges.layout {f a b} (changes : ScalarChanges f a b) :
    a.map scalarLayout = b.map scalarLayout := by
  induction changes with
  | nil => rfl
  | cons h _ ih => simp [h.layout, ih]

/-- Every variable known full on entry to the construct is still full on exit. -/
theorem ScalarChanges.full {f a b} (changes : ScalarChanges f a b) :
    ∀ vw ∈ a.zip b, initialized vw.1.uninit [] = true → initialized vw.2.uninit [] = true := by
  induction changes with
  | nil => simp
  | cons head tail ih =>
    intro vw mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact head.full
    · exact ih vw mem

/-- A construct with no outer assignments preserves all variable facts. -/
theorem ScalarChanges.unchanged (vars : List VarState) : ScalarChanges (fun _ => false) vars vars := by
  induction vars with
  | nil => exact .nil
  | cons v rest ih => exact .cons ⟨rfl, id, by simp⟩ ih

/-- An assignment to a variable that is no reference among `R` writes that
variable. -/
theorem ScalarChanges.assignVar {R : List Name} {x : Name} {e : Expr} {a b : List VarState}
    (notR : x ∉ R) (changes : ScalarChanges (· == x) a b) :
    ScalarChanges (fun z => scalarWrites R z (.assign (.var x) e)) a b :=
  funext (fun z => by simp [scalarWrites, notR] : ∀ z, (z == x) = scalarWrites R z (.assign (.var x) e)) ▸
    changes

/-- Consecutive constructs can write a variable when either construct can. -/
theorem ScalarChanges.then_ {f g a b c} (one : ScalarChanges f a b) (two : ScalarChanges g b c) :
    ScalarChanges (fun x => f x || g x) a c := by
  induction one generalizing c with
  | nil => cases two; exact .nil
  | cons h1 rest ih =>
    cases two with
    | cons h2 more =>
      apply ScalarChanges.cons _ (ih more)
      refine ⟨h1.layout.trans h2.layout, h2.full ∘ h1.full, ?_⟩
      have names := congrArg Prod.fst h1.layout
      simp only [scalarLayout] at names
      rw [h2.empty, h1.empty]
      simp only [← names, Bool.not_or, Bool.and_assoc]

/-- A checker may add new locals at the front. The trailing variables
are the original scope and carry the statement's initialization effects. -/
def BlockChanges (writes : Name → Bool) (before after : List VarState) : Prop :=
  ∃ new outer, after = new ++ outer ∧ ScalarChanges writes before outer

/-- The suffix left by endScope consists of exactly the affected outer variables. -/
theorem BlockChanges.outer {f before after} (change : BlockChanges f before after) :
    ScalarChanges f before (after.drop (after.length - before.length)) := by
  obtain ⟨new, old, rfl, effects⟩ := change
  have length : before.length = old.length := by simpa using congrArg List.length effects.layout
  simpa [length] using effects

/-- A checker operation that leaves the locals alone has no assignment effect. -/
theorem BlockChanges.unchanged (vars : List VarState) : BlockChanges (fun _ => false) vars vars :=
  ⟨[], vars, rfl, ScalarChanges.unchanged vars⟩

/-- A declaration adds a fresh local without assigning an existing one. -/
theorem BlockChanges.declare (vars : List VarState) (v : VarState) :
    BlockChanges (fun _ => false) vars (v :: vars) := ⟨[v], vars, rfl, ScalarChanges.unchanged vars⟩

/-- Effects from a larger scope split at a given prefix boundary. -/
theorem ScalarChanges.split {f a b c} (changes : ScalarChanges f (a ++ b) c) :
    ∃ pre rest, c = pre ++ rest ∧ ScalarChanges f a pre ∧ ScalarChanges f b rest := by
  induction a generalizing c with
  | nil => exact ⟨[], c, rfl, .nil, changes⟩
  | cons v rest ih =>
    cases changes with
    | cons head tail =>
      obtain ⟨pre, post, rfl, first, last⟩ := ih tail
      exact ⟨_ :: pre, post, rfl, .cons head first, last⟩

/-- Joining consecutive block summaries discards no effect on outer locals. -/
theorem BlockChanges.then_ {f g a b c} (one : BlockChanges f a b) (two : BlockChanges g b c) :
    BlockChanges (fun x => f x || g x) a c := by
  obtain ⟨xs, outer, rfl, first⟩ := one
  obtain ⟨ys, final, rfl, second⟩ := two
  obtain ⟨pre, rest, rfl, _, last⟩ := second.split
  exact ⟨ys ++ pre, rest, by simp, first.then_ last⟩

end MojoGrimoire.Soundness
