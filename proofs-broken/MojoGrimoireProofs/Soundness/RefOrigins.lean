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
    | alias os may ss tmp =>
      cases tmp with
      | true => simp [found, access] at named
      | false =>
        obtain ⟨b, bound, o, mem, origin⟩ := frame.origins _ _ os may ss found access
        rw [resolvePlace_alias found access]
        exact ⟨rebase o p, List.mem_map_of_mem mem, here.rebase bound origin⟩
    | _ =>
      rw [resolvePlace_plain fun w seen => by rw [found] at seen; cases seen; simp [access]]
      exact ⟨p, List.mem_singleton_self p, here⟩
  | none =>
    rw [resolvePlace_plain fun w seen => by rw [found] at seen; cases seen]
    exact ⟨p, List.mem_singleton_self p, here⟩

/-- A `ref` binding to a place, accepted and run, keeps the agreement of
the checker's references with the run's, when checking the indices of the
place keeps the names, types and access of the variables. -/
theorem refDecl_frame {prog : Program} {sig : FunDecl} {s out : Check.State} {env env' : Env} {x : Name}
    {p : Place} {fuel : Nat} {refs : Bool} {m m' : Machine} (frame : RefFrame s.vars env)
    (indices : ∀ mid, (checkIndices prog p).run s = .ok ((), mid) → Aligned s.vars mid.vars)
    (rooted : valueRooted prog p = pure false)
    (accepted : (checkSimple prog sig (.refDecl x (.place p))).run s = .ok ((), out))
    (ran : (execStmt prog fuel refs env (.refDecl x (.place p))).run m = (.ok env', m')) :
    RefFrame out.vars env' := by
  obtain ⟨mid, t, may, ss, tmp, fresh, checked, read, temp, rfl⟩ := refPlace_ok rooted accepted
  obtain ⟨n, _, _, r, located, rfl⟩ := execRef_ok ran
  have same := indices mid checked
  have now := frame.aligned same
  obtain ⟨v, seen⟩ := locatePlace_root read
  refine now.push (v := ⟨x, t, _, _, _, _, _, _⟩) (b := ⟨r, false, _, true, none⟩) ?_ ?_ ?_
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
  have rooted : valueRooted prog p = pure false := by
    clear accepted ran
    induction fields with
    | root => rfl
    | field _ _ ih => exact ih
  refine refDecl_frame frame (fun mid checked => ?_) rooted accepted ran
  rw [field_indices prog p fields] at checked
  cases checked
  exact Aligned.refl _

end MojoGrimoire.Soundness
