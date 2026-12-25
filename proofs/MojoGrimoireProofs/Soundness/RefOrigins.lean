import MojoGrimoireProofs.Check.RefFacts
import MojoGrimoireProofs.Soundness.RefPlaces
import MojoGrimoireProofs.Soundness.ScalarOperand

/-!
The references of a run point into the origins that the checker records.
The checker gives each `ref` binding its origins, the places it may point
into, and never looks at the run. The run binds it to one reference. The
two agree (`RefFrame`) when that reference lies at one of the origins and
each origin starts from a variable not bound with `ref`. The agreement
holds where a function starts (`RefFrame.start`). Under it, a place
reached through any chain of references is located at one of the places
that the checker says it may be (`placeRef_origins`). A `ref` binding keeps
it: one to a variable or its fields always (`refFields_frame`), one to any
other place once checking its indices keeps the variables
(`refDecl_frame`).

A reference that may point into a temporary is left out, since its origins
leave the temporary out. The agreement says where a reference points, not
that a value is there: a list may shrink under a reference that the program
no longer uses.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp
open MojoGrimoire.Check.RefFacts MojoGrimoire.Check.TypeCleanup

/-- The checker's variables `vars` and the variables `env` of the run agree
on their references. Each origin starts from a variable in scope that is no
reference, and a reference that may not point into a temporary is bound to
a reference that lies at one of its origins. -/
structure RefFrame (vars : List VarState) (env : Env) : Prop where
  rooted : Rooted vars
  origins : ∀ x v os ss m, vars.find? (·.name == x) = some v → v.access = .alias os ss m false →
    ∃ b, env.lookup x = some b ∧ ∃ o ∈ os, At env o b.ref

/-- Where no variable of the checker is a reference, as at the start of a
function, the agreement holds. -/
theorem RefFrame.start {vars : List VarState} (plain : ∀ v ∈ vars, ¬ v.access matches .alias ..) (env : Env) :
    RefFrame vars env := by
  constructor
  · intro x v os ss m tmp found access
    exact absurd (by rw [access]) (plain v (List.mem_of_find?_eq_some found))
  · intro x v os ss m found access
    exact absurd (by rw [access]) (plain v (List.mem_of_find?_eq_some found))

/-- The agreement depends on the names, the types and the access of the
checker's variables, and not on which of their parts are initialized. -/
theorem RefFrame.aligned {vars other : List VarState} {env : Env} (frame : RefFrame vars env)
    (same : Aligned vars other) : RefFrame other env := by
  constructor
  · intro x v os ss m tmp found access o mem
    obtain ⟨w, found', -, access'⟩ := same.symm.find x v found
    obtain ⟨root, seen, plain⟩ := frame.rooted x w os ss m tmp found' (access'.trans access) o mem
    obtain ⟨root', seen', -, access''⟩ := same.find _ root seen
    exact ⟨root', seen', by rw [access'']; exact plain⟩
  · intro x v os ss m found access
    obtain ⟨w, found', -, access'⟩ := same.symm.find x v found
    exact frame.origins x w os ss m found' (access'.trans access)

/-- A new variable of a fresh name keeps the agreement. If it is a
reference, its origins start from variables in scope that are no
references, and it is bound to a reference at one of them, unless it may
point into a temporary. -/
theorem RefFrame.push {vars : List VarState} {env : Env} (frame : RefFrame vars env) {v : VarState}
    {b : Binding} (fresh : vars.find? (·.name == v.name) = none)
    (roots : ∀ os ss m tmp, v.access = .alias os ss m tmp → ∀ o ∈ os,
      ∃ w, vars.find? (·.name == (splitPlace o).1) = some w ∧ ¬ w.access matches .alias ..)
    (origin : ∀ os ss m, v.access = .alias os ss m false → ∃ o ∈ os, At env o b.ref) :
    RefFrame (v :: vars) ((v.name, b) :: env) := by
  have past {o : Place} {w : VarState} {r : Ref} (seen : vars.find? (·.name == (splitPlace o).1) = some w)
      (here : At env o r) : At ((v.name, b) :: env) o r := by
    refine here.congr ?_
    have ne : ((splitPlace o).1 == v.name) = false := by
      rw [beq_eq_false_iff_ne]
      intro eq
      rw [eq, fresh] at seen
      cases seen
    simp [List.lookup, ne]
  refine ⟨frame.rooted.push fresh roots, fun x u os ss m found access => ?_⟩
  by_cases here : (v.name == x) = true
  · simp only [List.find?_cons, here, Option.some.injEq] at found
    subst found
    obtain ⟨o, mem, at_⟩ := origin os ss m access
    obtain ⟨w, seen, -⟩ := roots os ss m false access o mem
    exact ⟨b, by simp [List.lookup, ← eq_of_beq here], o, mem, past seen at_⟩
  · simp only [List.find?_cons, here] at found
    obtain ⟨c, bound, o, mem, at_⟩ := frame.origins x u os ss m found access
    obtain ⟨w, seen, -⟩ := frame.rooted x u os ss m false found access o mem
    have ne : (x == v.name) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      simp at here
    exact ⟨c, by simp [List.lookup, ne, bound], o, mem, past seen at_⟩

/-- Running a `ref` binding to a place adds one variable that the function
does not own, bound to a reference that locating the place gives. -/
theorem execRef_ok {prog : Program} {fuel : Nat} {refs : Bool} {env env' : Env} {x : Name} {p : Place}
    {m m' : Machine} (ok : (execStmt prog fuel refs env (.refDecl x (.place p))).solo m = (.ok env', m')) :
    ∃ n s s' r, (placeRef prog n env p).solo s = (.ok r, s') ∧
      env' = (x, ⟨r, false, refTy prog env (.place p), true, none⟩) :: env := by
  cases fuel with
  | zero => simp only [execStmt] at ok; cases ok
  | succ n =>
    simp only [execStmt] at ok
    obtain ⟨_, _, ok⟩ := runNested_ok ok
    obtain ⟨r, _, located, last⟩ := runBind_ok ok
    cases last
    cases n with
    | zero => simp only [evalRef] at located; cases located
    | succ k =>
      simp only [evalRef] at located
      obtain ⟨s, s', located⟩ := runNested_ok located
      exact ⟨k, s, s', r, located, rfl⟩

/-- Running a `ref` binding to a bound variable is never stuck. It binds
the new name to the variable's own reference and changes nothing else, or
runs out of fuel or stack. -/
theorem execRef_var {env : Env} {y : Name} {b : Binding} (bound : env.lookup y = some b) (prog : Program)
    (fuel : Nat) (refs : Bool) (x : Name) (m : Machine) :
    ReadOnly (execStmt prog fuel refs env (.refDecl x (.place (.var y)))) m
      ((x, ⟨b.ref, false, b.ty, true, none⟩) :: env) := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    have located : ReadOnly (evalRef prog n env (.place (.var y))) m b.ref := by
      cases n with
      | zero => exact ReadOnly.out _ _
      | succ k => simp only [evalRef]; exact (readVariableRef bound prog k m).nested 1
    have ty : refTy prog env (.place (.var y)) = b.ty := by simp [refTy, Interp.placeTy, bound]
    simp only [execStmt, ty]
    apply ReadOnly.nested
    apply located.bind
    exact ReadOnly.pure _ m

end MojoGrimoire.Soundness
