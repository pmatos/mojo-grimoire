import MojoGrimoireProofs.Soundness.StructReadCheck
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Check.OperatorNames
import MojoGrimoireProofs.Check.PointerCallReads

/-!
What the checker finds of the type of an argument of `print` by its form
alone, to record what `print` may change through the pointers in it: for a
number or a `Bool` of the fragment, a type that leads nowhere.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- The type that a variable in scope has as a place is its own. -/
theorem placeAt_var {prog : Program} {vars : List VarState} {x : Name} {v : VarState}
    (found : vars.find? (·.name == x) = some v) {l : Located}
    (at' : placeAt prog (scopeOrigins prog vars) (.var x) = some l) : l.ty = v.ty := by
  rw [placeAt] at at'
  simp only [scopeOrigins, found, Option.bind_eq_bind, Option.bind_some] at at'
  repeat' split at at'
  all_goals
    cases at'
    rfl

/-- The type of a place of fields is the one that its path of fields leads to. -/
theorem placeAt_fields {prog : Program} {vars : List VarState} {x : Name} {v : VarState}
    (found : vars.find? (·.name == x) = some v) : ∀ {p : Place} {l : Located} {u : Ty}, placeRoot p = some x →
      pathTy prog v.ty p = some u → placeAt prog (scopeOrigins prog vars) p = some l → l.ty = u
  | .var y, l, u, root, typed, at' => by
    simp only [placeRoot, Option.some.injEq] at root
    simp only [pathTy, Option.some.injEq] at typed
    subst root
    exact typed ▸ placeAt_var found at'
  | .field q f, l, u, root, typed, at' => by
    obtain ⟨s, sd, before, declares, declared, -⟩ := pathTy_field typed
    rw [placeAt] at at'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at at'
    obtain ⟨m, inner, t, field, eq⟩ := at'
    rw [placeAt_fields (p := q) found root before inner] at field
    cases ok : fieldOf prog (.struct s) f with
    | error => rw [ok] at field; cases field
    | ok =>
      rw [ok] at field
      cases field
      obtain rfl := Check.fieldOf_found declares.found (Check.fieldTy_declared declared) (declaredTy_some.mp declared).2 ok
      cases eq
      split <;> rfl
  | .index .., _, _, root, _, _ | .transferred _, _, _, root, _, _ | .deref .., _, _, root, _, _ => by
    cases root

/-- A number or a `Bool` of the fragment has a type by its form that leads a call nowhere, if it has one. -/
theorem ScalarTypedAs.leads {prog : Program} {strict : Prop} {vars : List VarState} {e : Expr} {t u : Ty}
    (typed : ScalarTypedAs prog strict vars e t) (scalar : t = .int ∨ t = .bool)
    (formed : exprTyAt prog (scopeOrigins prog vars) e = some u) : reachesNothing u = true := by
  have plain {w : Ty} (h : w = .int ∨ w = .bool) : reachesNothing w = true := by rcases h with rfl | rfl <;> rfl
  cases typed with
  | int | bool =>
    rw [exprTyAt] at formed
    cases formed
    rfl
  | var found | refVar found =>
    rw [exprTyAt] at formed
    obtain ⟨l, at', rfl⟩ := Option.map_eq_some_iff.mp formed
    exact placeAt_var found at' ▸ plain scalar
  | field found root _ _ path =>
    rw [exprTyAt] at formed
    obtain ⟨l, at', rfl⟩ := Option.map_eq_some_iff.mp formed
    exact placeAt_fields found root path at' ▸ plain scalar
  | elem found _ list =>
    rw [exprTyAt] at formed
    obtain ⟨l, at', rfl⟩ := Option.map_eq_some_iff.mp formed
    rw [placeAt] at at'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at at'
    obtain ⟨m, root, at'⟩ := at'
    have ty := (placeAt_var found root).trans list
    simp only [ty, Located.element] at at'
    split at at' <;> cases at' <;> first | exact plain scalar | (split <;> exact plain scalar)
  | call callee =>
    rw [exprTyAt, callSig_of_found callee.ordinary callee.free callee.found] at formed
    cases formed
    have none := reachesNothing_plain (plain scalar)
    simp only [substOrigins, (Check.funSig_of_noOut callee.noOut false).1, none]
    exact plain scalar
  | len free builtin | lenList free builtin =>
    obtain ⟨err, fails⟩ := callSig_missing (prog := prog) len_ordinary free (fun _ => by decide +kernel) builtin
    rw [exprTyAt, fails] at formed
    cases formed
  | unary | binary | short => rw [exprTyAt] at formed <;> first | cases formed | (intros; contradiction)
  | print | construct | initializer => rcases scalar with h | h <;> cases h

end MojoGrimoire.Soundness
