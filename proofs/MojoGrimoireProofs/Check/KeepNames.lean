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

/-- Each successful run, where an error can reach the state, keeps the record of `x` and only adds variables
before the others, none named `x`. -/
def Settles (x : Name) (m : CheckM Unit) : Prop :=
  ∀ s a out, s.phantom = false → m.run s = .ok (a, out) → out.phantom = false ∧ visible x out = visible x s ∧
    ∃ new, out.vars.map VarState.name = new ++ s.vars.map VarState.name ∧ x ∉ new

/-- Each successful run, where an error can reach the state, keeps the record of `x` and the names of all
the variables. -/
def ScopeKeeps (x : Name) (m : CheckM Unit) : Prop :=
  ∀ s a out, s.phantom = false → m.run s = .ok (a, out) → visible x out = visible x s ∧
    out.vars.map VarState.name = s.vars.map VarState.name

theorem Steady.settles {x : Name} {m : CheckM Unit} (steady : Steady x m) : Settles x m := by
  intro s a out reached run
  have same := steady s out a run
  have quiet : out.phantom = false := (congrArg Prod.fst same).trans reached
  simp only [steadyView, reached, quiet, Bool.false_eq_true, ite_false, Prod.mk.injEq, true_and] at same
  exact ⟨quiet, same.1, [], by simp [same.2], by simp⟩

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

theorem endScope_vars (prog : Program) (n : Nat) (s out : State) (a : Unit)
    (run : (endScope prog n).run s = .ok (a, out)) : out.vars = s.vars.drop (s.vars.length - n) := by
  unfold endScope at run
  obtain ⟨_, _, got, run⟩ := bind_success run
  cases got
  dsimp only at run
  split at run
  · obtain ⟨_, mid, ends, run⟩ := bind_success run
    have same : mid = s := by
      refine (?ended : ReadOnly _) _ _ _ ends
      keep_steps
    subst same
    cases run
    rfl
  · cases run
    rfl

/-- A scope whose block settles `x` keeps it, and the names of all the variables. -/
theorem checkScope_keeps (prog : Program) (sig : FunDecl) {x : Name} {b : List Stmt}
    (body : Settles x (checkBlock prog sig b)) : ScopeKeeps x (checkScope prog sig b) := by
  intro s a out reached run
  simp only [checkScope] at run
  obtain ⟨_, _, got, run⟩ := bind_success run
  cases got
  obtain ⟨_, mid, ran, run⟩ := bind_success run
  obtain ⟨-, same, new, named, absent⟩ := body _ _ _ reached ran
  have len : mid.vars.length - s.vars.length = new.length := by
    have lengths := congrArg List.length named
    simp only [List.length_map, List.length_append] at lengths
    omega
  have dropped := drop_new new mid.vars _ named absent
  have outVars := endScope_vars prog _ _ _ _ run
  rw [len] at outVars
  refine ⟨?_, ?_⟩
  · show out.vars.find? _ = s.vars.find? _
    rw [outVars, dropped.2]
    exact same
  · rw [outVars, dropped.1]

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
  · show (a.vars.map (phantomState a.kept)).map VarState.name = _
    rw [List.map_map]
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_apply, phantomState]
    split <;> split <;> rfl
  split
  · exact aligned.symm
  split
  · rfl
  refine zipWith_names (fun _ _ => ?_) _ _ aligned
  rfl

end MojoGrimoire.Check.Untouched
