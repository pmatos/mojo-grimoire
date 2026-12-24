import MojoGrimoireProofs.Soundness.Ended.StripStructs
import MojoGrimoireProofs.Soundness.Ended.CallEnd

/-!
The struct that an initializer starts with, none of whose fields holds a value.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S : St} {q : Program} {c : Name} {sd : StructDecl}

/-- The program `prog` has the plain structs of `q`, with the same fields. -/
def SameStructs (q prog : Program) : Prop := ∀ c sd, plainStruct q c = some sd → ∃ sd', dataStruct prog c = some sd' ∧ sd'.fields = sd.fields

theorem SameStructs.refl : SameStructs q q := fun _ sd k => ⟨sd, plain_data k, rfl⟩

theorem SameStructs.strip : SameStructs q (stripProgram q) := fun _ sd k => ⟨stripStruct sd, plain_data (strip_plainStruct k), rfl⟩

/-- The computations `x`, by their fuel, give `a` with the fuel `n` or more, and with less may run out of it. -/
def Builds {α : Type} (x : Nat → EvalM α) (n : Nat) (a : α) : Prop :=
  (∀ m, x m = Pure.pure a ∨ x m = Interp.fail .outOfFuel) ∧ ∀ m, n ≤ m → x m = Pure.pure a

theorem fail_bind {α β : Type} (e : RunError) (f : α → EvalM β) : (Interp.fail e >>= f) = Interp.fail e := rfl

theorem Builds.bind {α β : Type} {x : Nat → EvalM α} {f : Nat → α → EvalM β} {n : Nat} {a : α} {b : β} (g : Builds x n a) (h : Builds (f · a) n b) :
    Builds (fun m => x m >>= f m) n b := by
  refine ⟨fun m => ?_, fun m le => ?_⟩
  · rcases g.1 m with e | e
    · simp only [e, pure_bind]; exact h.1 m
    · exact .inr (show (x m >>= f m) = _ by rw [e, fail_bind])
  · simp only [g.2 m le, pure_bind, h.2 m le]

theorem Builds.pure {α : Type} {n : Nat} {a : α} : Builds (fun _ => Pure.pure a) n a := ⟨fun _ => .inl rfl, fun _ _ => rfl⟩

theorem Builds.own {α : Type} {x : Nat → EvalM α} {n : Nat} {a : α} (g : Builds x n a) (m : Nat) : Own t (x m) s fun b s' => b = a ∧ s' = s := by
  rcases g.1 m with e | e
  · rw [e]; exact .pure ⟨rfl, rfl⟩
  · rw [e]; exact Own.fuel

theorem Builds.det {α : Type} {x : Nat → EvalM α} {n : Nat} {a : α} (g : Builds x n a) : Det T x S a S :=
  ⟨n, fun N D hN _ => by rw [g.2 N hN]; rfl⟩

/-- The blanks of the fields `fs` of a struct. -/
def blanks (prog : Program) (m : Nat) (fs : List (Name × Ty)) : EvalM (List (Name × Value)) :=
  fs.mapM fun (f, t) => do Pure.pure (f, ← blankOf prog m t)

theorem lift_blanks (prog : Program) (m : Nat) (fs : List (Name × Ty)) :
    (liftM (fs.mapM fun (f, t) => do Pure.pure (f, ← blankOf prog m t) : StepM (List (Name × Value))) : EvalM _) = blanks prog m fs := by
  unfold blanks
  rw [lift_mapM]
  simp only [lift_bind, lift_pure]

theorem blanks_parts {n : Nat} (one : ∀ {ty : Ty} {p : Parts}, partsOf q n ty = some p → p.solid = true → (∀ s, p ≠ .done s) →
    ∃ v, Fits (p.all false) v ∧ ∀ prog, SameStructs q prog → Builds (blankOf prog · ty) n v) :
    ∀ {fs : List (Name × Ty)} {p : Parts}, fieldParts (partsOf q n) c fs = some p → p.solid = true →
      ∃ gs, Fits (p.all false) (.struct c gs) ∧ ∀ prog, SameStructs q prog → Builds (blanks prog · fs) n gs
  | [], _, k, _ => by
    cases k
    exact ⟨[], rfl, fun _ _ => by unfold blanks; simp only [List.mapM_nil]; exact .pure⟩
  | (f, ty) :: fs, _, k, solid => by
    rw [fieldParts] at k
    obtain ⟨a, ka, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨r, kr, rfl⟩ := Option.map_eq_some_iff.mp k
    have parts : a.solid = true ∧ r.solid = true ∧ ∀ s, a ≠ .done s := by
      cases a with
      | done => simp [Parts.solid] at solid
      | _ => simp only [Parts.solid, Bool.and_eq_true] at solid; exact ⟨by first | exact solid.1 | rfl, by first | exact solid.2 | exact solid, nofun⟩
    obtain ⟨v, fv, gv⟩ := one ka parts.1 parts.2.2
    obtain ⟨gs, fits, all⟩ := blanks_parts one kr parts.2.1
    refine ⟨(f, v) :: gs, ⟨c, v, gs, rfl, fv, fits⟩, fun prog same => ?_⟩
    unfold blanks
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    exact (gv prog same).bind ((all prog same).bind .pure)

theorem blank_parts : ∀ {n : Nat} {ty : Ty} {p : Parts}, partsOf q n ty = some p → p.solid = true → (∀ s, p ≠ .done s) →
    ∃ v, Fits (p.all false) v ∧ ∀ prog, SameStructs q prog → Builds (blankOf prog · ty) n v
  | 0, _, _, k, _, _ => by cases k
  | n + 1, ty, p, k, solid, full => by
    have scalar (e : ∀ prog m, blankOf prog (m + 1) ty = Pure.pure .uninit) (prog : Program) : Builds (blankOf prog · ty) (n + 1) .uninit := by
      refine ⟨fun m => ?_, fun m le => ?_⟩
      · cases m with
        | zero => exact .inr (by simp only [blankOf]; rfl)
        | succ m => exact .inl (by simp only [e, lift_pure])
      · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        simp only [e, lift_pure]
    rw [partsOf.eq_def] at k
    simp only at k
    split at k
    · cases k; exact ⟨.uninit, rfl, fun prog _ => scalar (fun _ _ => by simp only [blankOf]) prog⟩
    · cases k; exact ⟨.uninit, rfl, fun prog _ => scalar (fun _ _ => by simp only [blankOf]) prog⟩
    · rename_i c
      obtain ⟨sd, plain, k⟩ := Option.bind_eq_some_iff.mp k
      obtain ⟨gs, fits, all⟩ := blanks_parts blank_parts k solid
      refine ⟨.struct c gs, fits, fun prog same => ?_⟩
      obtain ⟨sd', data, fields⟩ := same c sd plain
      have filled : sd'.fields.isEmpty = false := by
        rw [fields]
        cases e : sd.fields with
        | nil => rw [e] at k; cases k; exact absurd rfl (full c)
        | cons => rfl
      have own : c.endsWith "}" = false := (plain_parts plain).2.2.2.2.2
      have step (m : Nat) : (liftM (blankOf prog (m + 1) (.struct c)) : EvalM Value) = (do Pure.pure (.struct c (← blanks prog m sd'.fields))) := by
        simp only [blankOf, heldStruct_own own, data, filled, Bool.false_eq_true, ite_false, lift_bind, lift_pure, lift_blanks]
      have all := (all prog same).bind (f := fun _ gs => Pure.pure (Value.struct c gs)) .pure
      rw [← fields] at all
      refine ⟨fun m => ?_, fun m le => ?_⟩
      · cases m with
        | zero => exact .inr (by simp only [blankOf]; rfl)
        | succ m => simp only [step]; exact all.1 m
      · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        simp only [step]; exact all.2 m (by omega)
    · cases k

/-- The struct that both runs give an initializer. -/
theorem empty_parts {p : Parts} (k : structParts q c = some p) (plain : plainStruct q c = some sd) (solid : p.solid = true) :
    ∃ v, isStruct v = true ∧ Fits (p.all false) v ∧ Builds (emptyStruct q · sd) q.structs.length v ∧
      Builds (emptyStruct (stripProgram q) · (stripStruct sd)) q.structs.length v := by
  obtain ⟨sd', plain', fine⟩ := structParts_plain k
  rw [plain] at plain'; cases plain'
  obtain ⟨gs, fits, all⟩ := blanks_parts blank_parts fine solid
  have name := plain_name plain
  refine ⟨.struct c gs, rfl, fits, ?_, ?_⟩
  · unfold emptyStruct
    simp only [name, lift_bind, lift_pure, lift_blanks]
    exact (all q .refl).bind .pure
  · unfold emptyStruct
    simp only [show (stripStruct sd).name = c from name, lift_bind, lift_pure, lift_blanks]
    exact (all _ .strip).bind .pure

end MojoGrimoire.Soundness.Ended
