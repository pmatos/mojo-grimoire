import MojoGrimoireProofs.Soundness.Ended.Writes

/-!
What `append` and `pop` do to a list of values with no parts.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {v : Value}

theorem Flat.readValue (f : Flat v) : Interp.readValue v = Pure.pure v := by
  unfold Interp.readValue
  rw [f.initialized]; rfl

theorem listMethod_cases {m : Name} {k : Nat} (is : listMethod m k = true) : m = "append" ∧ k = 1 ∨ m = "pop" ∧ k ≤ 1 := by
  simpa only [listMethod, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using is

theorem Flat.refilled {es made : Storage Value} {cap size : Nat} (f : Flat (.list made size)) : Flat (.refilled es cap made size) := by
  obtain ⟨counted, all⟩ := Flat.list.mp f
  have same (b : Nat) : ({ made with buffer := b } : Storage Value).toList = made.toList := by
    rw [Storage.toList_eq, Storage.toList_eq]; rfl
  exact Flat.list.mpr ⟨by unfold Storage.Counted; rw [same]; exact counted, by rw [same]; exact all⟩

/-- `append` and `pop` stop the run, or write another list to the variable and give a value with no parts. -/
theorem listMethodOn_flat {es : Storage Value} {cap : Nat} {m : Name} {vs : List Value} (is : listMethod m vs.length = true)
    (f : Flat (.list es cap)) (flat : ∀ v ∈ vs, Flat v) :
    (∃ e, Hard (.error e) ∧ ∀ r, listMethodOn r es cap m vs = fail e) ∨
    ∃ w u, Flat w ∧ Kept u ∧ ∀ r, listMethodOn r es cap m vs = (do writeRef r u; Pure.pure (.value w)) := by
  obtain ⟨counted, all⟩ := Flat.list.mp f
  have one {i : Nat} {v : Value} (e : es[i]? = some v) : Flat v := all v (List.mem_of_getElem? ((Storage.getElem?_toList es i).trans e))
  rcases listMethod_cases is with ⟨rfl, len⟩ | ⟨rfl, len⟩
  · match vs, len with
    | [v], _ =>
      refine .inr ⟨.none, _, flat_none, Flat.keptList (Flat.refilled (Flat.list.mpr ⟨counted.push v, ?_⟩)), fun r => rfl⟩
      intro w hw
      rw [Storage.toList_push, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact all w hw
      · exact (flat v (.head _)).narrow
  · match vs, len with
    | [], _ =>
      cases e : es[es.length - 1]? with
      | none => exact .inl ⟨.indexOutOfBounds, trivial, fun r => by simp only [listMethodOn, e]⟩
      | some v =>
        refine .inr ⟨v, .list (es.take (es.length - 1)) cap, one e, Flat.keptList (Flat.list.mpr ⟨counted.take _, fun w hw => ?_⟩), fun r => ?_⟩
        · rw [Storage.toList_take] at hw
          exact all w (List.mem_of_mem_take hw)
        · simp only [listMethodOn, e, (one e).readValue, lift_pure, pure_bind]
    | [k], _ =>
      have int : (∃ e, Hard (.error e) ∧ asInt k = fail e) ∨ ∃ i, asInt k = Pure.pure i := by
        cases k <;> first | exact .inr ⟨_, rfl⟩ | exact .inl ⟨.stuck _, trivial, rfl⟩
      rcases int with ⟨e, hard, int⟩ | ⟨i, int⟩
      · exact .inl ⟨e, hard, fun r => by simp only [listMethodOn, int]; rfl⟩
      · by_cases inside : (0 ≤ i && i < es.length) = true
        · cases e : es[i.toNat]? with
          | none => exact .inl ⟨.indexOutOfBounds, trivial, fun r => by simp only [listMethodOn, int, position, inside, ite_true, lift_pure, pure_bind, e]⟩
          | some v =>
            refine .inr ⟨v, .refilled es cap (.ofList (es.toList.eraseIdx i.toNat)), one e, Flat.keptList (Flat.refilled (Flat.list.mpr ⟨.ofList _, fun w hw => ?_⟩)), fun r => ?_⟩
            · rw [Storage.toList_ofList] at hw
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
              exact (all u (List.mem_of_mem_eraseIdx hu)).narrow
            · simp only [listMethodOn, int, position, inside, ite_true, lift_pure, pure_bind, e, (one e).readValue]
        · exact .inl ⟨.indexOutOfBounds, trivial, fun r => by simp only [listMethodOn, int, position, inside, pure_bind]; rfl⟩

/-- `append` and `pop` read the list first. -/
theorem listMethodRun_eq {equal : Bool → Ty → Side → Side → EvalM Bool} {drop : Value → EvalM Unit} {copy : Value → EvalM Value} {fuel : Nat}
    {elem : Ty} {r : Ref} {m : Name} {vs : List Value} {sides : List Side} (is : listMethod m vs.length = true) :
    ∃ k, listMethodRun equal drop copy fuel elem r m vs sides = (readRef r (elements := false) : EvalM Value) >>= k ∧
      (∀ es cap, k (.list es cap) = listMethodOn r es cap m vs) ∧
      ∀ v, Flat v → (∀ es cap, v ≠ .list es cap) → k v = stuck s!"{m} on a value that is not a list" := by
  refine ⟨_, rfl, fun es cap => ?_, fun v f no => ?_⟩
  rotate_left
  · cases v <;> first | rfl | exact absurd rfl (no _ _) | (simp [Flat] at f; done)
  rcases listMethod_cases is with ⟨rfl, len⟩ | ⟨rfl, len⟩
  · match vs, len with
    | [v], _ => rfl
  · match vs, len with
    | [], _ => rfl
    | [v], _ => rfl

/-- What a call of `append` or `pop` does. -/
theorem listCall_eq {equal : Bool → Ty → Side → Side → EvalM Bool} {ty : Option Ty} {operand : Expr → EvalM Operand} {load : Operand → EvalM Value}
    {getter : GetterCall} {drop : Value → EvalM Unit} {before : EvalM Unit} {finish : EvalM Value → EvalM Unit} {fuel : Nat} {r : Ref}
    {m : Name} {args : List Expr} {copy : Value → EvalM Value} (is : listMethod m args.length = true) :
    listCall equal ty operand (loadResult load getter) drop copy none before finish fuel r m args = (do
      let ss ← loadFirst (fun o : Expr × Operand => listArgRank m o.1 o.2) (fun o => do
        match ← loadResult load getter o.2 with
        | .ref r => do Pure.pure ((none, ← copy (← readRef r)), none)
        | .value v => Pure.pure ((none, v), none))
        (← args.mapM fun e => do Pure.pure (e, ← listOperand operand false e))
      before
      let res ← dropOnRaise drop (Thunk.mk fun _ => ss.filterMap (·.2)) (listMethodRun equal drop copy fuel (Interp.seqElem (ty.getD .unknown)) r m
        ((ss.map (·.1)).map (·.2)) (ss.map (·.1)))
      finish (Pure.pure res.owned)
      (ss.filterMap (·.2)).forM drop
      Pure.pure res) := by
  have facts : (toArrayLength? m).isSome = false ∧ (m == "__iter__") = false ∧ extendsBySpan m = false ∧ (sliceOf m) = none ∧
      (∀ view, readsInPlace view m = false) ∧ listMethodName m = m ∧ m ≠ "index" ∧
      BinOp.ofMethod m = none := by
    rcases listMethod_cases is with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide +kernel, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide +kernel, by decide, by decide, by decide⟩
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈⟩ := facts
  unfold listCall
  simp only [f₁, f₂, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false, listArgs, f₅, f₆, withMoves, f₃, f₄, bind_assoc, pure_bind]
  split
  · exact absurd rfl f₇
  · simp only [bind_assoc, pure_bind]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
    have none : heldComparison? ty m = none := by cases ty <;> simp [heldComparison?, f₈]
    simp only [none]
    exact bind_congr fun res => by cases res <;> rfl

end MojoGrimoire.Soundness.Ended
