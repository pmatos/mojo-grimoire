import MojoGrimoireProofs.Soundness.Uncopied

/-!
No expression of the fragments fills a hidden variable (`tempsIn`): what a program writes names none, and
elaboration adds none to these programs. So what a call of `print` leaves to die is what its arguments gave.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A variable, or a field of one, holds no expression that fills a hidden variable. -/
theorem rooted_fills : ∀ {p : Place} {x : Name}, placeRoot p = some x → rootTemps p = []
  | .var _, _, _ => rfl
  | .field p _, _, root => by
    simp only [placeRoot] at root
    simpa only [rootTemps] using rooted_fills root

/-- The arguments `args` fill no hidden variable when none of them does. -/
theorem tempsList_fills : ∀ {args : List Expr}, (∀ a ∈ args, tempsIn a = []) → tempsList args = []
  | [], _ => rfl
  | a :: args, each => by
    rw [tempsList, each a (.head _), tempsList_fills fun b mem => each b (.tail _ mem), List.append_nil]

mutual
/-- An expression of the fragment fills no hidden variable. -/
theorem opExpr_fills {prog : Program} {P : List (Name × Ty)} : ∀ {e : Expr}, opExpr prog P e = true → tempsIn e = []
  | .int _, _ | .bool _, _ => rfl
  | .place (.var _), _ | .place (.index (.var _) _), _ => rfl
  | .place (.field p f), h => by
    have ⟨x, root⟩ : ∃ x, placeRoot (.field p f) = some x := by
      cases root : placeRoot (.field p f) with
      | none => simp [opExpr, fieldRead, root] at h
      | some x => exact ⟨x, rfl⟩
    simpa only [tempsIn] using rooted_fills root
  | .call f args, h => by
    simp only [opExpr, Bool.and_eq_true] at h
    simpa only [tempsIn] using opActuals_fills h.2
  | .unary op a, h => by
    simp only [opExpr, Bool.and_eq_true] at h
    simpa only [tempsIn] using opExpr_fills h.2
  | .binary op a b, h => by
    simp only [opExpr, Bool.and_eq_true] at h
    simp only [tempsIn, opExpr_fills h.1, opExpr_fills h.2, List.append_nil]
  | .place (.deref ..), h | .place (.transferred _), h => by simp [opExpr, fieldRead] at h
  | .place (.index (.field ..) _), h | .place (.index (.index ..) _), h | .place (.index (.deref ..) _), h
  | .place (.index (.transferred _) _), h => by simp [opExpr, fieldRead] at h
  | .num _, h | .str _, h | .transfer _, h | .copy _, h | .method .., h | .callValue .., h | .list .., h | .listInit .., h | .funRef _, h
  | .withDrops .., h | .temp .., h => by simp [opExpr] at h

/-- An argument of the fragment fills no hidden variable. -/
theorem opArg_fills {prog : Program} {P : List (Name × Ty)} : ∀ {e : Expr}, opArg prog P e = true → tempsIn e = []
  | .call f args, h => by
    unfold opArg at h
    split at h
    · simp only [Bool.and_eq_true] at h
      simpa only [tempsIn] using opActuals_fills h.1.2
    · simp only [opExpr, Bool.and_eq_true] at h
      simpa only [tempsIn] using opActuals_fills h.2
  | .place p, h => opExpr_fills (e := .place p) (by simpa only [opArg] using h)
  | .unary op a, h => by
    simp only [opArg, opExpr, Bool.and_eq_true] at h
    simpa only [tempsIn] using opExpr_fills h.2
  | .binary op a b, h => by
    simp only [opArg, opExpr, Bool.and_eq_true] at h
    simp only [tempsIn, opExpr_fills h.1, opExpr_fills h.2, List.append_nil]
  | .int _, _ | .bool _, _ => rfl
  | .num _, h | .str _, h | .transfer _, h | .copy _, h | .method .., h | .callValue .., h | .list .., h | .listInit .., h | .funRef _, h
  | .withDrops .., h | .temp .., h => by simp [opArg, opExpr] at h

/-- Neither do the arguments of a call of the fragment. -/
theorem opActuals_fills {prog : Program} {P : List (Name × Ty)} : ∀ {args : List Expr} {params : List Param},
    opActuals prog P args params = true → tempsList args = []
  | [], _, _ => rfl
  | a :: args, params, h => by
    obtain ⟨head, tail⟩ := opActuals_cons h
    have first : tempsIn a = [] := by
      rcases head with head | head
      · exact opArg_fills head
      · cases a with
        | place p =>
          cases root : placeRoot p with
          | none => simp [forwardPlace, root] at head
          | some x => simpa only [tempsIn] using rooted_fills root
        | _ => simp [forwardPlace] at head
    rw [tempsList, first, opActuals_fills tail, List.append_nil]
end

/-- A borrow that a call passes on fills no hidden variable. -/
theorem Forwarded.fills {prog : Program} {vars : List VarState} {a : Expr} {prm : Param} (h : Forwarded prog vars a prm) :
    tempsIn a = [] := by
  obtain ⟨-, p, x, v, rfl, root, -⟩ := h
  simpa only [tempsIn] using rooted_fills root

/-- An expression that the fragments type fills no hidden variable. -/
theorem ScalarTypedAs.fills {prog : Program} {strict : Prop} {vars : List VarState} {e : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict vars e t) : tempsIn e = [] := by
  have actuals {args : List Expr} {params : List Param} (arity : args.length = params.length)
      (each : ∀ a prm, (a, prm) ∈ args.zip params → ¬ Forwarded prog vars a prm → tempsIn a = []) : tempsList args = [] :=
    tempsList_fills fun a mem => by
      obtain ⟨prm, among⟩ := zip_partner arity mem
      by_cases borrowed : Forwarded prog vars a prm
      · exact borrowed.fills
      · exact each a prm among borrowed
  induction typed with
  | int | bool | var | refVar | elem | lenList => rfl
  | call _ _ _ arity _ _ _ _ each => simpa only [tempsIn] using actuals arity each
  | initializer _ _ _ _ _ arity _ _ _ _ each => simpa only [tempsIn] using actuals arity each
  | len _ _ _ _ arg => simpa only [tempsIn, tempsList, List.append_nil] using arg
  | print _ _ _ arity _ _ each =>
    simp only [tempsIn]
    exact tempsList_fills fun a mem => have ⟨t, among⟩ := zip_partner arity.symm mem; each a t among
  | construct _ _ _ _ arity _ each =>
    simp only [tempsIn]
    exact tempsList_fills fun a mem => have ⟨d, among⟩ := zip_partner arity mem; each a d among
  | unary _ _ _ _ arg => simpa only [tempsIn] using arg
  | binary _ _ _ _ _ _ left right => simp only [tempsIn, left, right, List.append_nil]
  | short _ _ _ still left => simp only [tempsIn, left, still, List.append_nil]
  | field _ root => simpa only [tempsIn] using rooted_fills root

end MojoGrimoire.Soundness
