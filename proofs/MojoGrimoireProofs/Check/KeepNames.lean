import MojoGrimoireProofs.Check.KeepSimple

/-!
What a statement and a scope keep of the variables. A statement settles a
variable `x` if it keeps the record of `x` and only adds variables before
the others, none named `x`. A scope keeps the record of `x` and the names
of all the variables if its block settles `x`, since the scope removes the
variables it adds. A conditional and a loop settle `x` if their scopes
keep it.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

/-- Each successful run keeps the record of `x` and only adds variables
before the others, none named `x`. -/
def Settles (x : Name) (m : CheckM Unit) : Prop :=
  ∀ s a out, m.run s = .ok (a, out) → visible x out = visible x s ∧
    ∃ new, out.vars.map VarState.name = new ++ s.vars.map VarState.name ∧ x ∉ new

/-- Each successful run keeps the record of `x` and the names of all the variables. -/
def ScopeKeeps (x : Name) (m : CheckM Unit) : Prop :=
  ∀ s a out, m.run s = .ok (a, out) → visible x out = visible x s ∧
    out.vars.map VarState.name = s.vars.map VarState.name

theorem ScopeKeeps.keeps {x : Name} {m : CheckM Unit} (kept : ScopeKeeps x m) : Keeps x m :=
  fun s a out run => (kept s a out run).1

theorem Steady.settles {x : Name} {m : CheckM Unit} (steady : Steady x m) : Settles x m := by
  intro s a out run
  have same := steady s out a run
  simp only [steadyView, Prod.mk.injEq] at same
  exact ⟨same.1, [], by simp [same.2], by simp⟩

/-- Dropping the records of the new names keeps the others, and the
record of a name that is not new. -/
theorem drop_new {x : Name} : (new : List Name) → (vars : List VarState) → (rest : List Name) →
    vars.map VarState.name = new ++ rest → x ∉ new →
    (vars.drop new.length).map VarState.name = rest ∧
      (vars.drop new.length).find? (·.name == x) = vars.find? (·.name == x)
  | [], _, _, named, _ => ⟨by simpa using named, rfl⟩
  | _ :: _, [], _, named, _ => by cases named
  | n :: new, v :: vars, rest, named, absent => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at named
    simp only [List.mem_cons, not_or] at absent
    have dropped := drop_new new vars rest named.2 absent.2
    have other : (v.name == x) = false := by
      rw [named.1]
      exact beq_false_of_ne fun same => absent.1 same.symm
    simp only [List.length_cons, List.drop_succ_cons, List.find?_cons, other]
    exact dropped

/-- Merging two lists of records aligned by name, with a merge that keeps
the first name, keeps the names. -/
theorem zipWith_names {merge : VarState → VarState → VarState} (keepName : ∀ a b, (merge a b).name = a.name) :
    (left right : List VarState) → left.map VarState.name = right.map VarState.name →
      (left.zipWith merge right).map VarState.name = left.map VarState.name
  | [], _, _ => rfl
  | _ :: _, [], named => by cases named
  | a :: rest, b :: tail, named => by
    simp only [List.map_cons, List.cons.injEq] at named
    simp [keepName, zipWith_names keepName rest tail named.2]

theorem joinStates_names {a b : State} (aligned : a.vars.map VarState.name = b.vars.map VarState.name) :
    (joinStates a b).vars.map VarState.name = a.vars.map VarState.name := by
  unfold joinStates
  split
  · exact aligned.symm
  split
  · rfl
  refine zipWith_names (fun _ _ => ?_) _ _ aligned
  rfl

end MojoGrimoire.Check.Untouched
