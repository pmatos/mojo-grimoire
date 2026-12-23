import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Soundness.ScalarMutCheck

/-!
The check of a call of the fragment once its callee's signature is found:
a function of the program or an initializer. Besides mutable scalar variables, a
function can borrow read-only struct parameters and their fields.
These borrows may repeat. The check rechecks
places, requires that each variable passed `mut` may change and that no
two reach the same variable, records the variables they reach as changed,
and returns the signature's result, changing nothing else.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A call of the fragment's expressions calls a function that runs no
code of a struct. -/
theorem opExpr_free {prog : Program} {P : List (Name × Ty)} {f : Name} {args : List Expr}
    (h : opExpr prog P (.call f args) = true) : structFree prog f = true := by
  simp only [opExpr, Bool.and_eq_true] at h
  exact h.1.2

/-- A variable that the struct parameters do not name is a scalar or a
list. -/
theorem LocalVars.unnamed {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (locals : LocalVars L R P vars) {f : Name} (notP : P.lookup f = none) :
    ∀ v ∈ vars, v.name = f → (v.ty = .int ∨ v.ty = .bool) ∨ ∃ u, v.ty = .list u := by
  intro v mem name
  rcases locals v mem with ⟨-, -, ⟨-, ⟨-, ty⟩ | ⟨-, u, ty, -⟩⟩ | ⟨named, -⟩⟩ | ⟨-, -, -, ty, -⟩
  · exact .inl ty
  · exact .inr ⟨u, ty⟩
  · rw [name, notP] at named
    cases named
  · exact .inl ty

/-- Each extra argument form is a place, and the corresponding
parameter borrows a struct. -/
theorem opActuals_parts {prog P} : ∀ {args params}, opActuals prog P args params = true →
    (∀ a ∈ args, opArg prog P a = true ∨ ∃ p, a = .place p) ∧
    ∀ a prm, (a, prm) ∈ args.zip params →
      opArg prog P a = true ∨ structParam prog prm = true ∧ forwardPlace prog P a = true
  | [], _, _ => by simp
  | a :: rest, params, h => by
    obtain ⟨head, tail⟩ := opActuals_cons h
    obtain ⟨all, paired⟩ := opActuals_parts tail
    constructor
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | mem
      · refine head.imp_right fun hb => ?_
        obtain ⟨p, _, _, _, eq, -⟩ := forwardPlace_parts hb
        exact ⟨p, eq⟩
      · exact all b mem
    · cases params with
      | nil => simp
      | cons prm prms =>
        intro b q mem
        simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
        rcases mem with ⟨rfl, rfl⟩ | mem
        · simp only [opActuals, Bool.and_eq_true, Bool.or_eq_true, List.head?_cons, Option.any_some] at h
          exact h.1
        · exact paired b q mem

/-- Checking again the literals among arguments of the fragment reads the
state: there are none. -/
theorem scalarRecheckLiterals {P : List (Name × Ty)} (prog : Program) (s : Check.State) :
    ∀ (args : List Expr) (ks : List Nat), (∀ a ∈ args, opArg prog P a = true ∨ ∃ p, a = .place p) →
      CheckReads (recheckLiterals prog args ks) s (fun _ => True)
  | a :: rest, k :: ks, fields => by
    have none : literalLocs prog a = pure [] := by
      rcases fields a (.head _) with field | ⟨p, rfl⟩
      · exact ScalarCheck.scalarLiteralLocs field
      · rfl
    rw [Check.recheckLiterals_cons prog a rest k ks none]
    exact scalarRecheckLiterals prog s rest ks fun b mem => fields b (.tail _ mem)
  | [], _, _ => by rw [Check.recheckLiterals_nil]; exact CheckReads.pure _ trivial
  | _ :: _, [], _ => by rw [Check.recheckLiterals_cons_nil]; exact CheckReads.pure _ trivial

/-- Arguments typed at the fields of a fieldwise initializer are typed at
the struct's fields. -/
theorem typed_fields {prog : Program} {strict : Prop} {vars : List VarState} {args : List Expr}
    {fields : List (Name × Ty)}
    (typed : ∀ a prm, (a, prm) ∈ args.zip (fields.map fun (x, t) => (⟨.owned, x, t⟩ : Param)) →
      ¬ Forwarded prog vars a prm → ScalarTypedAs prog strict vars a prm.ty) :
    ∀ a d, (a, d) ∈ args.zip fields → ScalarTypedAs prog strict vars a d.2 := by
  intro a d mem
  apply typed a ⟨.owned, d.1, d.2⟩
  · rw [List.zip_map_right]
    exact List.mem_map.mpr ⟨(a, d), mem, rfl⟩
  · intro borrow
    simpa [structParam] using borrow.1

end MojoGrimoire.Soundness
