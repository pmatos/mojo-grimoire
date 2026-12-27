import MojoGrimoireProofs.Soundness.Execution

/-!
What writing a text to the output of the program does to a machine
(`MojoGrimoire.Interp.writeText`). The output may still wait for the rest of a
character that the program wrote as bytes. The text then goes after those bytes,
and the run stops outside the subset if they are no text together.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Interp

/-- No part of a character waits on an output of a program with the system `y`. -/
def NothingWaits (y : Option System) : Prop := (y.map (·.unfinished)).getD [] = []

/-- Reading the machine goes on with it. -/
theorem get_step {α : Type} (f : Machine → EvalM α) (m : Machine) : (get >>= f : EvalM α) m = f m m := rfl

/-- Changing the machine goes on with the changed one. -/
theorem modify_step {α : Type} (g : Machine → Machine) (f : Unit → EvalM α) (m : Machine) :
    (modify g >>= f : EvalM α) m = f () (g m) := rfl

/-- Writing bytes changes only the output and the system, in a way that depends on
them and the bytes alone and leaves no function to call at the end, or stops the run outside the subset and changes nothing. -/
theorem putOutputBytes_ends (bytes : ByteArray) (o : Array String) (y : Option System) :
    (∃ o' y', (NothingLeft y → NothingLeft y') ∧ ∀ m : Machine, m.output = o → m.system = y →
      putOutputBytes 1 bytes m = .done () {m with output := o', system := y'}) ∨
    ∃ w, ∀ m : Machine, m.output = o → m.system = y → putOutputBytes 1 bytes m = .stopped (.outside w) m := by
  unfold putOutputBytes
  generalize whole : (y.bind (·.unfinished.lookup 1)).getD .empty = waiting
  cases read : textOf ((waiting ++ bytes).extract 0 ((waiting ++ bytes).size - unfinishedBytes (waiting ++ bytes))) with
  | error _ =>
    refine .inr ⟨"bytes on an output that are no UTF-8", ?_⟩
    rintro m rfl rfl
    rw [get_step]
    simp only [whole, read]
    rfl
  | ok text =>
    generalize kept : (waiting ++ bytes).extract ((waiting ++ bytes).size - unfinishedBytes (waiting ++ bytes))
      (waiting ++ bytes).size = left
    by_cases alone : (left.size != 0 && y.isNone) = true
    · refine .inr ⟨"a part of a character on an output", ?_⟩
      rintro m rfl rfl
      rw [get_step]
      simp only [whole, read, kept]
      rw [get_step, ite_eq_left alone]
      rfl
    · refine .inl ⟨if (!text.isEmpty) = true then o.push text else o,
        if (left.size != 0 || waiting.size != 0) = true then y.map fun s =>
          { s with unfinished := (if (left.size == 0) = true then [] else [(1, left)]) ++ s.unfinished.filter (·.1 != 1) } else y, ?_, ?_⟩
      · cases y <;> (intro none; split <;> exact none)
      rintro m rfl rfl
      rw [get_step]
      simp only [whole, read, kept]
      rw [get_step, ite_eq_right alone]
      by_cases waits : (left.size != 0 || waiting.size != 0) = true <;> by_cases shown : (!text.isEmpty) = true
      all_goals
        simp only [waits, shown, ite_true, ite_false, Bool.false_eq_true]
        rfl

/-- Writing a text changes only the output and the system, in a way that depends on
them and the text alone, or stops the run outside the subset and changes nothing.
Where no part of a character waits, the output gets the text and nothing else changes. -/
theorem writeText_ends (text : String) (o : Array String) (y : Option System) :
    (∃ o' y', (NothingWaits y → o' = o.push text ∧ y' = y) ∧ (NothingLeft y → NothingLeft y') ∧ ∀ m : Machine, m.output = o → m.system = y →
      (writeText 1 text).solo m = (.ok (), {m with output := o', system := y'})) ∨
    ∃ w, ¬NothingWaits y ∧ ∀ m : Machine, m.output = o → m.system = y → (writeText 1 text).solo m = (.error (.outside w), m) := by
  by_cases waits : NothingWaits y
  · refine .inl ⟨o.push text, y, fun _ => ⟨rfl, rfl⟩, id, ?_⟩
    rintro m rfl rfl
    have empty : ((m.system.map (·.unfinished)).getD [] == []) = true := beq_iff_eq.mpr waits
    have run : writeText 1 text m = (if ((m.system.map (·.unfinished)).getD [] == []) = true then putOutput 1 text
        else putOutputBytes 1 text.toUTF8 : EvalM Unit) m := rfl
    unfold Pausing.solo
    rw [run, ite_eq_left empty]
    rfl
  · have busy : ((y.map (·.unfinished)).getD [] == []) = false := beq_eq_false_iff_ne.mpr waits
    have run (m : Machine) (same : m.system = y) : writeText 1 text m = putOutputBytes 1 text.toUTF8 m := by
      subst same
      have step : writeText 1 text m = (if ((m.system.map (·.unfinished)).getD [] == []) = true then putOutput 1 text
          else putOutputBytes 1 text.toUTF8 : EvalM Unit) m := rfl
      rw [step, busy]
      rfl
    unfold Pausing.solo
    rcases putOutputBytes_ends text.toUTF8 o y with ⟨o', y', still, ends⟩ | ⟨w, ends⟩
    · exact .inl ⟨o', y', fun h => absurd h waits, still, fun m out sys => by rw [run m sys, ends m out sys]; rfl⟩
    · exact .inr ⟨w, waits, fun m out sys => by rw [run m sys, ends m out sys]; rfl⟩

/-- Writes texts to the output of the program, in order. -/
def sendTexts (texts : List String) : EvalM Unit := texts.forM (writeText 1)

theorem sendTexts_append (before after : List String) :
    sendTexts (before ++ after) = (sendTexts before >>= fun _ => sendTexts after) := by
  simp only [sendTexts, List.forM_eq_forM, List.forM_append]

theorem sendTexts_one (text : String) : sendTexts [text] = writeText 1 text := by
  simp only [sendTexts, List.forM_eq_forM, List.forM_cons, List.forM_nil, bind_pure_unit]

/-- Writing texts changes only the output and the system, in a way that depends on them
and the texts alone. The run may stop outside the subset, after some of the texts. Where no
part of a character waits, the output gets the texts and nothing else changes. -/
theorem sendTexts_ends : ∀ (texts : List String) (o : Array String) (y : Option System),
    (∃ o' y', (NothingWaits y → o' = o ++ texts.toArray ∧ y' = y) ∧ (NothingLeft y → NothingLeft y') ∧
      ∀ m : Machine, m.output = o → m.system = y →
        (sendTexts texts).solo m = (.ok (), {m with output := o', system := y'})) ∨
    ∃ w o' y', ¬NothingWaits y ∧ ∀ m : Machine, m.output = o → m.system = y →
      (sendTexts texts).solo m = (.error (.outside w), {m with output := o', system := y'})
  | [], o, y => .inl ⟨o, y, fun _ => ⟨by simp, rfl⟩, id, by rintro m rfl rfl; rfl⟩
  | text :: texts, o, y => by
    have first (m : Machine) : (sendTexts (text :: texts)).solo m = (writeText 1 text >>= fun _ => sendTexts texts).solo m := by
      rw [show text :: texts = [text] ++ texts from rfl, sendTexts_append, sendTexts_one]
    rcases writeText_ends text o y with ⟨o₁, y₁, plain, left, run⟩ | ⟨w, waits, run⟩
    · rcases sendTexts_ends texts o₁ y₁ with ⟨o₂, y₂, plain', left', run'⟩ | ⟨w, o₂, y₂, waits, run'⟩
      · refine .inl ⟨o₂, y₂, fun none => ?_, left' ∘ left, fun m out sys => ?_⟩
        · obtain ⟨rfl, rfl⟩ := plain none
          obtain ⟨rfl, rfl⟩ := plain' none
          exact ⟨by apply Array.ext'; simp, rfl⟩
        · rw [first, runReadBind, run m out sys]
          exact run' _ rfl rfl
      · refine .inr ⟨w, o₂, y₂, fun none => waits ((plain none).2 ▸ none), fun m out sys => ?_⟩
        rw [first, runReadBind, run m out sys]
        exact run' _ rfl rfl
    · refine .inr ⟨w, o, y, waits, fun m out sys => ?_⟩
      rw [first, runReadBind, run m out sys]
      subst out sys
      rfl

/-- Writing texts neither reads the store nor changes it, and leaves every location writable. -/
theorem sendTexts_store (texts : List String) (m : Machine) (store : Array Value) :
    (sendTexts texts).solo {m with store} = (((sendTexts texts).solo m).1, {((sendTexts texts).solo m).2 with store}) ∧
      ((sendTexts texts).solo m).2.store = m.store ∧ (Writable m → Writable ((sendTexts texts).solo m).2 ∨
        ∃ w, ((sendTexts texts).solo m).1 = .error (.outside w)) := by
  rcases sendTexts_ends texts m.output m.system with ⟨o, y, -, left, run⟩ | ⟨w, o, y, -, run⟩
  · rw [run m rfl rfl, run {m with store} rfl rfl]
    exact ⟨rfl, rfl, fun one => .inl ⟨one.1, one.2.1, left one.2.2⟩⟩
  · rw [run m rfl rfl, run {m with store} rfl rfl]
    exact ⟨rfl, rfl, fun _ => .inr ⟨w, rfl⟩⟩

end MojoGrimoire.Soundness
