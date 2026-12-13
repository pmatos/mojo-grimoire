import MojoGrimoire.Soundness.MixedCheck
import MojoGrimoire.Soundness.FieldBody

/-!
Preserve the source of each borrowed place across later argument
evaluations. A copied scalar need not keep its original value.
A struct temporary stays whole until the cleanup at call exit.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {vars : List VarState} {env : Env} {fd : FunDecl} {args : List Expr}
  {m : Machine} {building : Bool} {fuel : Nat} {allowed : List Ref} {accepted : checkProgram prog = .ok ()}

/-- A place keeps its exact path across all later evaluations. A
loaded argument can supply a value only in a non-mutable position. -/
def PendingOrigin (prog : Program) (vars : List VarState) (env : Env)
    (a : Expr) (prm : Param) (p : Pending) : Prop :=
  (∀ r, p = .arg (.place r) → FieldOrigin prog vars env (a, prm) r) ∧
  (∀ store v, pendingValue store p = .value v → prm.conv ≠ .mutable)

/-- Direct preparation gives a store-independent origin, even for
an operand to be copied from the final store. -/
theorem PreparedField.originOf {store a prm p}
    (h : PreparedField prog vars env store a prm p) : PendingOrigin prog vars env a prm p := by
  refine ⟨fun r eq => h.origin r (by rw [eq]; rfl), ?_⟩
  intro last v value
  simp [h.copied last v value]

/-- Argument evaluation follows the same traversal as scalar-root
calls. The final store types the pending values. The location check
applies to the actual arguments after loading from that store. -/
theorem evalArgs_mixed {n}
    (each : ∀ p ∈ fd.params, MixedParam prog p)
    (run : ArgsRunAt prog (.borrowed accepted allowed fuel) vars env fd args .mixed .mixed)
    (budget : n ≤ fuel)
    (frame : ScalarFrameAt true prog m.store vars env building) :
    Executes (evalArgs prog n env fd.params args) m (fun ps store =>
      let actual := ps.map (pendingValue store)
      actual.length = fd.params.length ∧ (∀ p ∈ ps, PendingLoads store p) ∧
      (∀ q x, (q, x) ∈ fd.params.zip actual → ArgAt prog env store q x true) ∧
      (∀ a q r, ((a, q), .place r) ∈ (args.zip fd.params).zip actual → FieldOrigin prog vars env (a, q) r) ∧
      (∀ q v, (q, .value v) ∈ fd.params.zip actual → q.conv ≠ .mutable) ∧
      OverwritesAt allowed env m.store store ∧
      (tempLocs actual).Nodup ∧ (∀ l ∈ tempLocs actual, m.store.size ≤ l) ∧
      (∀ x ∈ actual, ∀ b r, x ≠ .tempBack b r)) := by
  let ctx := EvalContext.borrowed accepted allowed fuel
  refine (evalArgsWith (ctx := ctx) (PendingOrigin prog vars env) fd.params args [] n m run.arity
    ?_ budget frame).weaken ?_
  · intro a prm mem k s ready now
    by_cases direct : CheckedFieldArg prog vars a prm
    · refine (direct.prepare now k _ _).weaken ?_
      rintro p after ⟨same, h⟩
      subst after
      have empty := h.direct []
      change tempLocs ([p].map (pendingValue s.store)) = [] at empty
      rw [tempLocs_map] at empty
      refine ⟨h.pending, OverwritesAt.refl _ _, h.originOf, by simp [empty], ?_⟩
      rintro b r rfl
      cases empty
    have typed := run.typed a prm mem direct
    have runs := run.runs a prm mem direct
    have immutable : prm.conv ≠ .mutable := fun writable => direct (run.checked.writable a prm mem writable)
    apply RunsAs.bind (q := fun p t => PreparedAt ctx env (PendingOrigin prog vars env) a prm s.store p t.store)
    · rcases each prm (List.of_mem_zip mem).2 with (scalar | struct) | ⟨writable, -⟩
      · have value : ValueTy prm.ty := by rcases (scalarParam_parts scalar).2 with h | h <;> simp [ValueTy, h]
        exact (prepareArg_value (ctx := ctx) scalar typed immutable (runs.1 value) k s ready now).runs.weaken
          fun p _ ⟨pending, effect, noPlace, noBack⟩ =>
            ⟨pending, effect, ⟨fun r h => absurd h (noPlace r), fun _ _ _ => immutable⟩,
              by simp [pendingTemps_scalar scalar pending noBack], noBack⟩
      · obtain ⟨S, ty⟩ := structParam_ty struct
        exact (prepareArg_struct (ctx := ctx) struct typed (runs.2 S ty) k s ready now).runs.weaken
          fun _ _ ⟨pending, effect, noPlace, high, noBack⟩ =>
            ⟨pending, effect, ⟨fun r h => absurd h (noPlace r), fun _ _ _ => immutable⟩, high, noBack⟩
      · exact absurd writable immutable
    · intro p _ h
      rw [intElemArg_eq_pure prog env prm a p (typedNoIndex typed now)]
      exact RunsAs.pure h
  · rintro ps store ⟨_, rfl, len, pending, facts, effect, distinct, high, noBack⟩
    refine ⟨by simp [len], ?_, pendingValues_args (fun q mem => (each q mem).type) pending,
      ?_, ?_, effect, by rwa [tempLocs_map], ?_, ?_⟩
    · intro p mem
      obtain ⟨q, pair⟩ := exists_zip_of_mem len mem
      exact (pending q p pair).loadsTyped (each q (List.of_mem_zip pair).1).type
    · intro a q r atArg
      rw [List.zip_map_right, List.mem_map] at atArg
      obtain ⟨⟨⟨b, u⟩, p⟩, position, eq⟩ := atArg
      simp only [Prod.map, id, Prod.mk.injEq] at eq
      obtain ⟨⟨rfl, rfl⟩, eq⟩ := eq
      rcases p with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;> cases eq
      exact (facts _ _ _ position).1 _ rfl
    · intro q v pair
      rw [List.zip_map_right, List.mem_map] at pair
      obtain ⟨⟨u, p⟩, position, eq⟩ := pair
      simp only [Prod.map, id, Prod.mk.injEq] at eq
      obtain ⟨rfl, eq⟩ := eq
      obtain ⟨a, -, h⟩ := argumentAt run.arity position
      exact (facts a _ _ h).2 store v eq
    · rw [tempLocs_map]
      exact fun l mem => (high l mem).1
    · exact pendingValues_noBack store noBack

end MojoGrimoire.Soundness
