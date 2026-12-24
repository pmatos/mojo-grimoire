import MojoGrimoire.Elab.LiveTree

/-!
The summaries that stand for the destinations of a body, and when they agree
with the slots live there (`ExitInputs`). They still agree inside each block of
an `if`, whose head decides where some of the ways out go (`ExitInputs.yesArm`,
`ExitInputs.noArm`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check LiveSum

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

/-- The inputs agree with the slots in scope at each way out that `leaves`
holds of and that reads them (`Slots.jumps`). -/
def ExitInputs (sl : Slots) (leaves : Way → Bool) (i : Inputs) (A : List Place) : Prop :=
  ∀ w, leaves w = true → sl.jumps w = true → ∀ d, (sl.exits.at w).contains d = (i (.out w)).mem A d

theorem ExitInputs.weaken {sl : Slots} {f g : Way → Bool} {i : Inputs} {A : List Place}
    (h : ExitInputs sl f i A) (le : ∀ w, g w = true → f w = true) : ExitInputs sl g i A :=
  fun w hw => h w (le w hw)

/-- The second block of an `if` sees the exits of the statement. -/
theorem ExitInputs.noArm {sl : Slots} {f : Way → Bool} {i : Inputs} {A : List Place}
    (h : ExitInputs sl f i A) (c : Expr) : ExitInputs (sl.noArm c) f i A := by
  unfold Slots.noArm
  split
  · intro w hw hj
    refine h w hw ?_
    rcases w with _ | _ | _ | _ <;> simp_all [Slots.jumps]
  · exact h

/-- The summary for a way that goes on from a cleanup finds the slots live where it goes. -/
theorem wayInput_mem {sl : Slots} {i : Inputs} {A : List Place} (w : Way)
    (hw : ∀ v, sl.wayOn w = some v → ∀ d, (sl.exits.at v).contains d = (i (.out v)).mem A d) (d : Place) :
    (sl.wayDest w).contains d = (wayInput sl i w).mem A d := by
  unfold Slots.wayDest wayInput
  cases h : sl.wayOn w with
  | some v => exact hw v h d
  | none => simp [ofPlaces_mem]

/-- The first block of an `if` sees each way out go where the inputs say,
when its second block has the summaries `tb`. -/
theorem ExitInputs.yesArm {sl : Slots} {c : Expr} {f g : Way → Bool} {i : Inputs} {A X : List Place}
    {tb : List LiveTree} {no : List Place → List Place} (h : ExitInputs sl g i A)
    (le : ∀ w v, f w = true → wayPast sl c w = some v → g v = true)
    (hx : ∀ d, X.contains d = (i .next).mem A d)
    (hb : ∀ Y S, (∀ d, Y.contains d = LiveSum.mem S A d) →
      ∀ d, (no Y).contains d = (blockSum tb (before S i)).mem A d) :
    ExitInputs (sl.yesArm c (sl.armExits c no X)) f (armInputs c (armSums sl c tb i) i) A := by
  intro w hw hj d
  by_cases hf : (c == .call "$finally" []) = true
  · have through := hb _ _ (wayInput_mem w fun v hv => h v (le w v hw (by simp [wayPast, hf, hv])) (wayOn_jumps hv)) d
    simp only [armInputs, armSums, hf, Bool.true_or, ↓reduceIte, WaySums.of_at]
    simp only [Slots.yesArm, Slots.armExits, hf, ↓reduceIte]
    rcases w with ⟨_ | _ | _⟩ | _ | _ | _ <;> exact through
  · simp only [Bool.not_eq_true] at hf
    by_cases hl : (c == .call "$leaving" []) = true
    · have ht : (c == .call "$try" []) = false := by rw [(Expr.beq_iff _ _).mp hl]; decide
      have hc : (c == casesHead) = false := head_ne hl (by decide)
      by_cases hr : w = .raised
      · subst hr
        have := h .raised (le _ _ hw (by simp [wayPast, hf, ht, hc]))
        simp only [Slots.yesArm, Slots.armExits, hf, hl, Bool.false_eq_true, ↓reduceIte] at hj ⊢
        simp only [armInputs, hf, ht, hc, Bool.or_false, Bool.false_and, bne_self_eq_false, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        exact this hj d
      · have hr' : (w != Way.raised) = true := by simpa using hr
        have through := hb _ _ (wayInput_mem w fun v hv =>
          h v (le w v hw (by simp [wayPast, hl, hr', hv])) (wayOn_jumps hv)) d
        simp only [armInputs, armSums, hl, hr', Bool.and_self, Bool.or_true, Bool.true_or, ↓reduceIte, WaySums.of_at]
        simp only [Slots.yesArm, Slots.armExits, hf, hl, Bool.false_eq_true, ↓reduceIte]
        rcases w with ⟨_ | _ | _⟩ | _ | _ | _ <;> first | exact absurd rfl hr | exact through
    simp only [Bool.not_eq_true] at hl
    by_cases ht : (c == .call "$try" []) = true
    · have hc : (c == casesHead) = false := head_ne ht (by decide)
      by_cases hr : w = .raised
      · subst hr
        have hn : before (i .next) i = i := by funext t; cases t <;> rfl
        have hd := hb X _ hx d
        rw [hn] at hd
        simp only [armInputs, armSums, hf, hl, ht, WaySums.of_at, Slots.yesArm, Slots.armExits, Exits.at,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true, Bool.true_or, Bool.or_self]
        exact hd
      · by_cases ha : w = .around
        · subst ha
          have hd := wayInput_mem (i := i) (A := A) .raised (fun v hv =>
            h v (le .around v hw (by simp [wayPast, hf, hl, ht, hv])) (wayOn_jumps hv)) d
          simp only [armInputs, armSums, hf, hl, ht, hc, WaySums.of_at, Slots.yesArm, Slots.armExits, Exits.at,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true, Bool.true_or, Bool.or_self]
          exact hd
        · have hr' : (w == Way.raised) = false := by simpa using hr
          have ha' : (w == Way.around) = false := by simpa using ha
          simp only [Slots.yesArm, hf, hl, ht, Bool.false_eq_true, ↓reduceIte] at hj ⊢
          simp only [armInputs, hf, hl, hc, hr', ha', Bool.or_self, Bool.and_false, Bool.false_and]
          have := h w (le w w hw (by simp [wayPast, hf, hl, hc, hr', ha']))
          rcases w with ⟨_ | _ | _⟩ | _ | _ | _ <;> first | exact absurd rfl hr | exact absurd rfl ha | exact this hj d
    · simp only [Bool.not_eq_true] at ht
      by_cases hc : (c == casesHead) = true
      · by_cases hn : w = .exit .nextCase
        · subst hn
          have hs : (c == .call "$success" []) = false := head_ne hc (by decide)
          have hd := hb X _ hx d
          rw [show before (i .next) i = i by funext t; cases t <;> rfl] at hd
          simp only [armInputs, armSums, hf, hl, ht, hs, hc, WaySums.of_at, Slots.yesArm, Slots.armExits, Exits.at,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true, Bool.or_self,
            Bool.false_and]
          exact hd
        · have hn' : (w == Way.exit .nextCase) = false := by simpa using hn
          simp only [Slots.yesArm, hf, hl, ht, hc, Bool.false_eq_true, ↓reduceIte] at hj ⊢
          simp only [armInputs, hf, hl, ht, hn', Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true,
            ↓reduceIte]
          have := h w (le w w hw (by simp [wayPast, hf, hl, ht, hn']))
          rcases w with ⟨_ | _ | _⟩ | _ | _ | _ <;> first | exact absurd rfl hn | exact this hj d
      · simp only [Bool.not_eq_true] at hc
        simp only [Slots.yesArm, hf, hl, ht, hc, Bool.false_eq_true, ↓reduceIte] at hj ⊢
        simp only [armInputs, hf, hl, ht, hc, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        exact h w (le w w hw (by simp [wayPast, hf, hl, ht, hc])) hj d

end MojoGrimoire.Elab
