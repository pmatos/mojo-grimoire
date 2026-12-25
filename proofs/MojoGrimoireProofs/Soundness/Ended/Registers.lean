import MojoGrimoireProofs.Soundness.Ended.Frame
import MojoGrimoireProofs.Soundness.Ended.Temporaries
import MojoGrimoireProofs.Soundness.RegisterArgs

/-!
Both runs read the same arguments when a call starts: those that pass in
registers. Neither changes a cell, and a plain struct passes in registers in
the one program exactly when it does in the other.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S : St} {env : Env} {q : Program}

/-- What holds of the parts of a value of a plain type does so in both programs. -/
theorem strip_partsHave {own : StructDecl → Option Bool} (same : ∀ sd, own (stripStruct sd) = own sd) (listed : Bool) :
    ∀ {n : Nat} {u : Ty} {p : Parts}, partsOf q n u = some p →
      ∀ m, partsHave (stripProgram q) own listed m u = partsHave q own listed m u
  | 0, _, _, k => by cases k
  | n + 1, u, p, k => by
    intro m
    unfold partsOf at k
    split at k
    · cases m <;> rfl
    · cases m <;> rfl
    · rename_i c
      obtain ⟨sd, plain, k⟩ := Option.bind_eq_some_iff.mp k
      cases m with
      | zero => rfl
      | succ m =>
        rw [partsHave, partsHave, plain_data plain, plain_data (strip_plainStruct plain)]
        simp only [Option.any_some, same]
        congr 1
        have fields : ∀ {fs : List (Name × Ty)} {p : Parts}, fieldParts (partsOf q n) c fs = some p →
            (fs.all fun (_, t) => partsHave (stripProgram q) own listed m (match t with | .list u => if isOptionalName c then u else t | t => t)) =
              fs.all fun (_, t) => partsHave q own listed m (match t with | .list u => if isOptionalName c then u else t | t => t) := by
          intro fs
          induction fs with
          | nil => intros; rfl
          | cons f fs ih =>
            intro p k
            obtain ⟨a, one, k⟩ := Option.bind_eq_some_iff.mp k
            obtain ⟨b, rest, -⟩ := Option.map_eq_some_iff.mp k
            rw [List.all_cons, List.all_cons, ih rest]
            congr 1
            obtain ⟨f, v⟩ := f
            cases v with
            | list => cases n <;> cases one
            | _ => exact strip_partsHave same listed one m
        exact fields k
    · cases k

theorem strip_inRegisters {c : Name} {p : Parts} (k : structParts q c = some p) :
    movesInRegisters (stripProgram q) (.struct c) = movesInRegisters q (.struct c) := by
  unfold movesInRegisters
  have size : (stripProgram q).structs.length = q.structs.length := by simp [stripProgram]
  rw [size]
  exact strip_partsHave (fun _ => rfl) false k _

/-- A value with the parts of a struct is one. -/
theorem Fits.isStruct {c : Name} {p : Parts} {v : Value} (k : structParts q c = some p) (fits : Fits p v) : isStruct v = true := by
  obtain ⟨sd, -, k⟩ := structParts_plain k
  revert k
  cases sd.fields with
  | nil => intro k; cases k; cases fits; rfl
  | cons f fs =>
    intro k
    obtain ⟨a, -, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp k
    obtain ⟨_, _, _, rfl, -⟩ := fits
    rfl

theorem goOk {ps : List Param} {ms : List Name} {as : List Arg} {k : Nat} (given : Given q s.store S.store env k ps ms as) :
    ∀ {g₀ : Held}, Ended.params q ps = some g₀ → Good s S →
      Sim t T (registerArgs.go q ps as) (fun _ => registerArgs.go (stripProgram q) ps as) s S
        fun xs Xs s' S' => Xs = xs ∧ s' = s ∧ S' = S ∧ Given q s.store S.store env k ps ms xs := by
  induction given with
  | nil =>
    intro g₀ _ g
    simp only [registerArgs.go]
    exact .pure g ⟨rfl, rfl, rfl, .nil⟩
  | @struct k k' prm ps ms as a r p one l b given ih =>
    intro g₀ known g
    have out : (prm.conv == .out) = false := by simpa using params_ins known _ (.head _)
    obtain ⟨c, g₁, name, one', rest, rfl⟩ := params_cons known
    rw [one] at one'
    cases one'
    obtain ⟨-, e⟩ | ⟨sn, _, ty, conv, parts, e⟩ := param_cases one
    · cases e
    cases e
    simp only [registerArgs.go, out, Bool.false_and, Bool.false_eq_true, ite_false]
    cases b with
    | temp path le =>
      simp only [pure_bind]
      exact (ih rest g).bind fun _ _ _ _ g ⟨e, e₁, e₂, given⟩ => by
        subst e e₁ e₂; exact .pure g ⟨rfl, rfl, rfl, .struct one l (.temp path le) given⟩
    | place look no e =>
      simp only [ty, strip_inRegisters parts]
      split
      · obtain ⟨v, w, a, a', -, part, fits⟩ := l
        have whole := (param_whole one fits).facts.1
        simp only [pure_bind]
        refine Sim.sureLeft (Has.readWhole ⟨v, a, part⟩ whole true) (Sim.bindRight (Has.readWhole ⟨v, a', part⟩ whole true).det ?_)
        exact (ih rest g).bind fun _ _ _ _ g ⟨e, e₁, e₂, given⟩ => by
          subst e e₁ e₂; exact .pure g ⟨rfl, rfl, rfl, .copied one (fits.isStruct parts) fits given⟩
      · simp only [pure_bind]
        exact (ih rest g).bind fun _ _ _ _ g ⟨e, e₁, e₂, given⟩ => by
          subst e e₁ e₂; exact .pure g ⟨rfl, rfl, rfl, .struct one l (.place look no e) given⟩
  | @place k prm ps ms as x b conv look path frame given ih =>
    intro g₀ known g
    obtain ⟨c, g₁, name, one, rest, rfl⟩ := params_cons known
    have out : (prm.conv == .out) = false := by rw [conv]; rfl
    have read : (prm.conv == .read) = false := by rw [conv]; rfl
    simp only [registerArgs.go, out, read, Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
    exact (ih rest g).bind fun _ _ _ _ g ⟨e, e₁, e₂, given⟩ => by
      subst e e₁ e₂; exact .pure g ⟨rfl, rfl, rfl, .place conv look path frame given⟩
  | @value k prm ps ms as w conv f given ih =>
    intro g₀ known g
    have out : (prm.conv == .out) = false := by simpa using params_ins known _ (.head _)
    obtain ⟨c, g₁, name, one, rest, rfl⟩ := params_cons known
    simp only [registerArgs.go, out, Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
    exact (ih rest g).bind fun _ _ _ _ g ⟨e, e₁, e₂, given⟩ => by
      subst e e₁ e₂; exact .pure g ⟨rfl, rfl, rfl, .value conv f given⟩
  | @copied k prm ps ms as w p one is fits given ih =>
    intro g₀ known g
    have out : (prm.conv == .out) = false := by simpa using params_ins known _ (.head _)
    obtain ⟨c, g₁, name, one', rest, rfl⟩ := params_cons known
    simp only [registerArgs.go, out, Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
    exact (ih rest g).bind fun _ _ _ _ g ⟨e, e₁, e₂, given⟩ => by
      subst e e₁ e₂; exact .pure g ⟨rfl, rfl, rfl, .copied one is fits given⟩

/-- Both runs pass the same arguments in registers, and neither changes a cell. -/
theorem registerOk {fd fd' : FunDecl} {ms : List Name} {as : List Arg} {k : Nat} (given : Given q s.store S.store env k fd.params ms as)
    {g₀ : Held} (known : Ended.params q fd.params = some g₀) (g : Good s S)
    (same : fd'.params = fd.params ∧ fd'.origin = fd.origin ∧ fd'.result = fd.result) :
    Sim t T (registerArgs q fd as) (fun _ => registerArgs (stripProgram q) fd' as) s S
      fun xs Xs s' S' => Xs = xs ∧ s' = s ∧ S' = S ∧ Given q s.store S.store env k fd.params ms xs := by
  unfold registerArgs
  rw [same.1, same.2.1, same.2.2]
  split
  · exact .pure g ⟨rfl, rfl, rfl, given⟩
  · exact goOk given known g

end MojoGrimoire.Soundness.Ended
