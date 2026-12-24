import MojoGrimoireProofs.Soundness.Ended.Shapes

/-!
Where the place of a struct that both runs borrow, or of a part of it, leads in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {T : Thunk (List Name)} {s S : St} {h : Held} {env : Env} {q : Program}

/-- A field of a struct with the parts `t` is there, with its parts. -/
theorem Fits.get {f : Name} : ∀ {t a : Parts} {v : Value}, Fits t v → t.get f = some a → ∃ w, v.get [.field f] = some w ∧ Fits a w
  | .leaf _, _, _, _, k | .done _, _, _, _, k => by simp [Parts.get] at k
  | .field g b r, a, v, fits, k => by
    obtain ⟨s, w, fs, rfl, fw, rest⟩ := fits
    rw [Parts.get] at k
    simp only [Value.get_nil, Value.get_field, List.lookup_cons]
    split at k
    · rename_i e
      split at k
      · cases k
      cases k
      exact ⟨w, by rw [e]; rfl, fw⟩
    · rename_i e
      have e : (f == g) = false := by simpa using e
      rw [e]
      simpa only [Value.get_nil, Value.get_field] using Fits.get rest k

theorem get_append (f : Name) : ∀ (ps : List Interp.Step) (v : Value), v.get (ps ++ [.field f]) = (v.get ps).bind (·.get [.field f])
  | [], v => rfl
  | .field g :: ps, v => by
    simp only [List.cons_append, Value.get_field]
    cases v with
    | struct s fs => simp only; cases fs.lookup g with | none => rfl | some w => exact get_append f ps w
    | _ => rfl
  | .listLength _ :: ps, v => by
    simp only [List.cons_append, Value.get_length]
    cases v with
    | list es c => exact get_append f ps _
    | _ => rfl
  | .elem i :: ps, v => by
    simp only [List.cons_append, Value.get_elem]
    cases v with
    | list es c => simp only; cases es[i]? with | none => rfl | some w => exact get_append f ps w
    | string text => simp only; cases textByte text i with | none => rfl | some w => exact get_append f ps w
    | _ => rfl
  | .bytes b :: ps, v => by
    simp only [List.cons_append, Value.get_bytes]
    cases v.throughWindow b with | none => rfl | some w => exact get_append f ps w

theorem Lent.get {s S : Array Value} {t a : Parts} {r : Ref} {f : Name} (l : Lent s S t r) (k : t.get f = some a) :
    Lent s S a { r with path := r.path ++ [.field f] } := by
  obtain ⟨v, w, c, c', is, part, fits⟩ := l
  obtain ⟨u, e, fu⟩ := fits.get k
  exact ⟨v, u, c, c', is, by rw [get_append, part]; exact e, fu⟩

/-- What the evaluator of places does with a place, whose parts it evaluates with a unit less. -/
abbrev partAt (prog : Program) (n : Nat) (env : Env) (p : Place) : EvalM Result :=
  placePart prog env (placeResult prog n env) (evalExpr prog n env) (evalResult prog n env) p

theorem placeResult_succ {prog : Program} (n : Nat) (p : Place) : placeResult prog (n + 1) env p = nested 1 (partAt prog n env p) := by
  rw [placeResult]

theorem placeRef_succ {prog : Program} (n : Nat) (p : Place) :
    placeRef prog (n + 1) env p = nested 1 (partAt prog n env p >>= Result.location) := by
  rw [placeRef]

/-- The way from the variable of a place to it, through fields. -/
def steps : Place → List Interp.Step
  | .field p f => steps p ++ [.field f]
  | _ => []

/-- The place that the steps `ps` lead to from the place `r`. -/
def onward (r : Ref) (ps : List Interp.Step) : Ref := { r with path := r.path ++ ps }

/-- Where the place of a struct, or of a field of one, leads. -/
theorem lentPart {t' : Thunk (List Name)} {prog : Program} (sc : Scope s.store S.store h env) : ∀ {p : Place} {t : Parts}, h.at p = some t →
    ∃ b r, env.lookup (root p) = some b ∧ Lent s.store S.store t r ∧
      (∀ n, Own t' (partAt q n env p) s fun a s' => a = .ref r ∧ s' = s) ∧
      Det T (fun N => partAt prog N env (stripPlace p)) S (.ref r) S ∧ root p ≠ "$frame" ∧ r = onward b.ref (steps p)
  | .var x, t, k => by
    obtain ⟨b, look, -, -, l, no⟩ := sc.struct k
    refine ⟨b, b.ref, look, l, fun n => ?_, ?_, no, by simp [onward, steps]⟩
    · simp only [partAt, placePart, lookupVar, look]
      exact .pure ⟨rfl, rfl⟩
    · rw [stripPlace]
      simp only [partAt, placePart, lookupVar, look]
      exact .pure
  | .field p f, t, k => by
    rw [Held.at] at k
    split at k
    · cases k
    · rename_i no
      obtain ⟨t₁, k, e⟩ := Option.bind_eq_some_iff.mp k
      obtain ⟨b, r, look, l, own, det, named, way⟩ := lentPart sc k
      have step (prog : Program) (p : Place) : fieldStep prog env p f = Pure.pure (.field f) := by simp [fieldStep, no]
      refine ⟨b, _, look, l.get e, fun n => ?_, ?_, named, by rw [way]; simp [onward, steps]⟩
      · simp only [partAt, placePart, step, pure_bind]
        cases n with
        | zero => exact Own.fuel
        | succ n =>
          rw [placeResult_succ]
          refine (Own.nested 1 (own n)).and fun a st ⟨e, e'⟩ => ?_
          subst e
          exact .pure ⟨rfl, e'⟩
      · rw [stripPlace]
        simp only [partAt, placePart, step, pure_bind]
        refine Det.succ ?_
        simp only [placeResult_succ]
        exact (Det.nested 1 det).bind .pure
  | .index .., _, k | .transferred _, _, k | .deref .., _, k => by simp [Held.at] at k

@[inherit_doc lentPart]
theorem lentPlace {t' : Thunk (List Name)} {prog : Program} (sc : Scope s.store S.store h env) {p : Place} {t : Parts} (k : h.at p = some t) :
    ∃ b r, env.lookup (root p) = some b ∧ Lent s.store S.store t r ∧
      (∀ n, Own t' (placeResult q n env p) s fun a s' => a = .ref r ∧ s' = s) ∧
      Det T (fun N => placeResult prog N env (stripPlace p)) S (.ref r) S := by
  obtain ⟨b, r, look, l, own, det, -⟩ := lentPart (q := q) (t' := t') (T := T) (prog := prog) sc k
  refine ⟨b, r, look, l, fun n => ?_, Det.succ ?_⟩
  · cases n with
    | zero => exact Own.fuel
    | succ n => rw [placeResult_succ]; exact Own.nested 1 (own n)
  · simp only [placeResult_succ]; exact Det.nested 1 det

@[inherit_doc lentPart]
theorem lentRef {t' : Thunk (List Name)} {prog : Program} (sc : Scope s.store S.store h env) {p : Place} {t : Parts} (k : h.at p = some t) :
    ∃ b r, env.lookup (root p) = some b ∧ Lent s.store S.store t r ∧ (∀ n, Own t' (placeRef q n env p) s fun a s' => a = r ∧ s' = s) ∧
      Det T (fun N => placeRef prog N env (stripPlace p)) S r S ∧ root p ≠ "$frame" ∧ r = onward b.ref (steps p) := by
  obtain ⟨b, r, look, l, own, det, named, way⟩ := lentPart (q := q) (t' := t') (T := T) (prog := prog) sc k
  refine ⟨b, r, look, l, fun n => ?_, Det.succ ?_, named, way⟩
  · cases n with
    | zero => exact Own.fuel
    | succ n =>
      rw [placeRef_succ]
      refine Own.nested 1 ((own n).and fun a st ⟨e, e'⟩ => ?_)
      subst e
      exact .pure ⟨rfl, e'⟩
  · simp only [placeRef_succ]; exact Det.nested 1 (det.bind .pure)

end MojoGrimoire.Soundness.Ended
