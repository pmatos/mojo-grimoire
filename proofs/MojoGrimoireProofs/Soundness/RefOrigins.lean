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
  origins : ∀ x v os m sub, vars.find? (·.name == x) = some v → v.access = .alias os m sub false →
    ∃ b, env.lookup x = some b ∧ ∃ o ∈ os, At env o b.ref

/-- Where no variable of the checker is a reference, as at the start of a
function, the agreement holds. -/
theorem RefFrame.start {vars : List VarState} (plain : ∀ v ∈ vars, ¬ v.access matches .alias ..) (env : Env) :
    RefFrame vars env := by
  constructor
  · intro x v os m sub tmp found access
    exact absurd (by rw [access]) (plain v (List.mem_of_find?_eq_some found))
  · intro x v os m sub found access
    exact absurd (by rw [access]) (plain v (List.mem_of_find?_eq_some found))

/-- Every reference that locating a place gives lies at one of the places
that the checker says the place may be, unless the place is reached through
a reference that may point into a temporary. -/
theorem placeRef_origins {prog : Program} {vars : List VarState} {env : Env} (frame : RefFrame vars env)
    {fuel : Nat} {p : Place} {m m' : Machine} {r : Ref}
    (named : (vars.find? (·.name == (splitPlace p).1)).any (·.access matches .alias _ _ _ true) = false)
    (ok : (placeRef prog fuel env p).run m = (.ok r, m')) : ∃ o ∈ resolvePlace vars p, At env o r := by
  have here := placeRef_at fuel p ok
  cases found : vars.find? (·.name == (splitPlace p).1) with
  | some v =>
    cases access : v.access with
    | alias os may sub tmp =>
      cases tmp with
      | true => simp [found, access] at named
      | false =>
        obtain ⟨b, bound, o, mem, origin⟩ := frame.origins _ _ os may sub found access
        rw [resolvePlace_alias found access]
        exact ⟨rebase o p, List.mem_map_of_mem mem, here.rebase bound origin⟩
    | _ =>
      rw [resolvePlace_plain fun w seen => by rw [found] at seen; cases seen; simp [access]]
      exact ⟨p, List.mem_singleton_self p, here⟩
  | none =>
    rw [resolvePlace_plain fun w seen => by rw [found] at seen; cases seen]
    exact ⟨p, List.mem_singleton_self p, here⟩

/-- The agreement depends on the names, the types and the access of the
checker's variables, and not on which of their parts are initialized. -/
theorem RefFrame.aligned {vars other : List VarState} {env : Env} (frame : RefFrame vars env)
    (same : Aligned vars other) : RefFrame other env := by
  constructor
  · intro x v os m sub tmp found access o mem
    obtain ⟨w, found', -, access'⟩ := same.symm.find x v found
    obtain ⟨root, seen, plain⟩ := frame.rooted x w os m sub tmp found' (access'.trans access) o mem
    obtain ⟨root', seen', -, access''⟩ := same.find _ root seen
    exact ⟨root', seen', by rw [access'']; exact plain⟩
  · intro x v os m sub found access
    obtain ⟨w, found', -, access'⟩ := same.symm.find x v found
    exact frame.origins x w os m sub found' (access'.trans access)

/-- A new variable of a fresh name keeps the agreement. If it is a
reference, its origins start from variables in scope that are no
references, and it is bound to a reference at one of them, unless it may
point into a temporary. -/
theorem RefFrame.push {vars : List VarState} {env : Env} (frame : RefFrame vars env) {v : VarState}
    {b : Binding} (fresh : vars.find? (·.name == v.name) = none)
    (roots : ∀ os m sub tmp, v.access = .alias os m sub tmp → ∀ o ∈ os,
      ∃ w, vars.find? (·.name == (splitPlace o).1) = some w ∧ ¬ w.access matches .alias ..)
    (origin : ∀ os m sub, v.access = .alias os m sub false → ∃ o ∈ os, At env o b.ref) :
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
  refine ⟨frame.rooted.push fresh roots, fun x u os m sub found access => ?_⟩
  by_cases here : (v.name == x) = true
  · simp only [List.find?_cons, here, Option.some.injEq] at found
    subst found
    obtain ⟨o, mem, at_⟩ := origin os m sub access
    obtain ⟨w, seen, -⟩ := roots os m sub false access o mem
    exact ⟨b, by simp [List.lookup, ← eq_of_beq here], o, mem, past seen at_⟩
  · simp only [List.find?_cons, here] at found
    obtain ⟨c, bound, o, mem, at_⟩ := frame.origins x u os m sub found access
    obtain ⟨w, seen, -⟩ := frame.rooted x u os m sub false found access o mem
    have ne : (x == v.name) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      simp at here
    exact ⟨c, by simp [List.lookup, ne, bound], o, mem, past seen at_⟩

/-- Running a `ref` binding to a place adds one variable that the function
does not own, bound to a reference that locating the place gives. -/
theorem execRef_ok {prog : Program} {fuel : Nat} {refs : Bool} {env env' : Env} {x : Name} {p : Place}
    {m m' : Machine} (ok : (execStmt prog fuel refs env (.refDecl x (.place p))).run m = (.ok env', m')) :
    ∃ n s s' r, (placeRef prog n env p).run s = (.ok r, s') ∧
      env' = (x, ⟨r, false, refTy prog env (.place p), true⟩) :: env := by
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
      ((x, ⟨b.ref, false, b.ty, true⟩) :: env) := by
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

/-- A `ref` binding to a place, accepted and run, keeps the agreement of
the checker's references with the run's, when checking the indices of the
place keeps the names, types and access of the variables. -/
theorem refDecl_frame {prog : Program} {sig : FunDecl} {s out : Check.State} {env env' : Env} {x : Name}
    {p : Place} {fuel : Nat} {refs : Bool} {m m' : Machine} (frame : RefFrame s.vars env)
    (indices : ∀ mid, (checkIndices prog p).run s = .ok ((), mid) → Aligned s.vars mid.vars)
    (accepted : (checkSimple prog sig (.refDecl x (.place p))).run s = .ok ((), out))
    (ran : (execStmt prog fuel refs env (.refDecl x (.place p))).run m = (.ok env', m')) :
    RefFrame out.vars env' := by
  obtain ⟨mid, t, may, sub, tmp, fresh, checked, read, temp, rfl⟩ := refPlace_ok accepted
  obtain ⟨n, _, _, r, located, rfl⟩ := execRef_ok ran
  have same := indices mid checked
  have now := frame.aligned same
  obtain ⟨v, seen⟩ := locatePlace_root read
  refine now.push (v := ⟨x, t, _, _, _, _, _, _⟩) (b := ⟨r, false, _, true⟩) ?_ ?_ ?_
  · cases found : mid.vars.find? (·.name == x) with
    | none => rfl
    | some w =>
      obtain ⟨u, before, -, -⟩ := same.symm.find x w found
      have := List.any_eq_false.mp fresh u (List.mem_of_find?_eq_some before)
      exact absurd (List.find?_some before) this
  · rintro os _ _ _ ⟨⟩ o mem
    exact now.rooted.resolve seen mem
  · intro os _ _ access
    simp only [Access.alias.injEq] at access
    obtain ⟨rfl, -, -, named⟩ := access
    obtain ⟨b1, -, hval⟩ := Check.CallInput.tempOrigin_place_ok prog p mid
    rw [temp] at hval
    have hpair : (tmp, mid) = (((mid.vars.find? (·.name == (splitPlace p).1)).any
        (·.access matches .alias _ _ _ true)) || b1, mid) := Except.ok.inj hval
    have h : tmp = (((mid.vars.find? (·.name == (splitPlace p).1)).any
        (·.access matches .alias _ _ _ true)) || b1) := congrArg Prod.fst hpair
    rw [named] at h
    exact placeRef_origins now (Bool.or_eq_false_iff.mp h.symm).1 located

/-- A `ref` binding to a variable or to fields of one, accepted and run,
keeps the agreement of the checker's references with the run's. -/
theorem refFields_frame {prog : Program} {sig : FunDecl} {s out : Check.State} {env env' : Env} {x : Name}
    {p : Place} {fuel : Nat} {refs : Bool} {m m' : Machine} (frame : RefFrame s.vars env)
    (fields : Fields p)
    (accepted : (checkSimple prog sig (.refDecl x (.place p))).run s = .ok ((), out))
    (ran : (execStmt prog fuel refs env (.refDecl x (.place p))).run m = (.ok env', m')) :
    RefFrame out.vars env' := by
  refine refDecl_frame frame (fun mid checked => ?_) accepted ran
  rw [field_indices prog p fields] at checked
  cases checked
  exact Aligned.refl _

end MojoGrimoire.Soundness
