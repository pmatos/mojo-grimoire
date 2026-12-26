import MojoGrimoireProofs.Soundness.OutputWrites
import MojoGrimoireProofs.Soundness.Ended.Elements

/-!
The line of a `print`. It is in a new cell, the last one, and sends its text in parts when it gets long.
What it sends and what it holds in the end depend only on the text that it is given.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

/-- What a line that holds `text` sends once it is given the piece `p`, and what it then holds. -/
def sentOf (text p : String) : List String × String :=
  if text.utf8ByteSize + p.utf8ByteSize ≤ lineBytes then ([], text ++ p)
  else
    let sent := if text.isEmpty then [] else [text]
    if p.utf8ByteSize ≤ lineBytes then (sent, p) else (sent ++ [p], "")

/-- What a line that holds `text` sends once it is given the pieces `ps`, and what it then holds. -/
def sentAll (text : String) : List String → List String × String
  | [] => ([], text)
  | p :: ps => ((sentOf text p).1 ++ (sentAll (sentOf text p).2 ps).1, (sentAll (sentOf text p).2 ps).2)

theorem flushed (text : String) : String.join (if text.isEmpty then [] else [text]) = text := by
  split
  · rename_i none; simp [String.isEmpty_iff.mp none]
  · simp [String.join]

theorem sentOf_join (text p : String) : String.join (sentOf text p).1 ++ (sentOf text p).2 = text ++ p := by
  unfold sentOf
  split
  · simp [String.join]
  · dsimp only
    split
    · rw [flushed]
    · rw [String.join_append, flushed]; simp [String.join]

theorem sentAll_join : ∀ (ps : List String) (text : String),
    String.join (sentAll text ps).1 ++ (sentAll text ps).2 = text ++ String.join ps
  | [], text => by simp [sentAll, String.join]
  | p :: ps, text => by
    rw [sentAll, String.join_append, String.append_assoc, sentAll_join ps, ← String.append_assoc, sentOf_join,
      String.append_assoc, ← String.toList_inj]
    simp [String.toList_join]

/-- Given a piece, a line sends what `sentOf` says. -/
theorem linePiece_sent (text p : String) : linePiece 1 text p = (do sendTexts (sentOf text p).1; pure (sentOf text p).2) := by
  unfold linePiece sentOf
  by_cases fits : text.utf8ByteSize + p.utf8ByteSize ≤ lineBytes
  · simp only [fits, ite_true, sendTexts, List.forM_eq_forM, List.forM_nil, pure_bind]
  · by_cases none : text.isEmpty = true <;> by_cases short : p.utf8ByteSize ≤ lineBytes <;>
      simp [fits, none, short, sendTexts]

theorem linePieces_sent : ∀ (ps : List String) (text : String),
    ps.foldlM (linePiece 1) text = (do sendTexts (sentAll text ps).1; pure (sentAll text ps).2)
  | [], text => by simp [sentAll, sendTexts]
  | p :: ps, text => by
    rw [List.foldlM_cons, linePiece_sent, sentAll, sendTexts_append]
    simp only [bind_assoc, pure_bind, linePieces_sent ps]

/-- The machine `m` with a line that holds `text` in a new cell. -/
def lined (m : Machine) (text : String) : Machine := { m with store := m.store.push (lineWriter 1 text) }

variable {m : Machine}

theorem readLine (one : Writable m) (text : String) :
    (liftM (readRef ⟨m.store.size, []⟩) : EvalM Value).solo (lined m text) = (.ok (lineWriter 1 text), lined m text) := by
  have look : (inspectRef ⟨m.store.size, []⟩).run (lined m text) = (.ok (lineWriter 1 text), lined m text) := by
    unfold inspectRef
    rw [runStepBind, runStepGet]
    simp only [lined, Array.getElem?_push_size, Value.get_nil]
    rfl
  have whole : (lineWriter 1 text).initialized = true := by simp [lineWriter, Value.initialized, Value.initializedFields]
  have noted : (noteAccess ⟨m.store.size, []⟩ .read).run (lined m text) = (.ok (), lined m text) :=
    noteAccess_alone (m := lined m text) one.alone _ .read false
  rw [runLift]
  unfold readRef
  rw [runStepBind, look]
  simp only [ite_true]
  rw [runStepBind, noted]
  simp only [lineWriter] at whole ⊢
  simp only [whole, readValue, Bool.not_true, Bool.false_and, Bool.true_or, Bool.false_eq_true, ite_false, ite_true]
  rfl

theorem writeLast (one : Writable m) (text : String) (v : Value) :
    (liftM (writeRef ⟨m.store.size, []⟩ v) : EvalM Unit).solo (lined m text) = (.ok (), { m with store := m.store.push v }) := by
  have set : (m.store.push (lineWriter 1 text)).set! m.store.size v = m.store.push v := by
    apply Array.ext'; simp
  rw [runLift]
  unfold writeRef
  rw [runStepBind, runStepGet]
  simp only [lined, one.1, List.contains_nil, Bool.false_eq_true, ite_false]
  rw [runStepBind, runStepGet]
  simp only [Array.getElem?_push_size, Value.set_nil]
  refine (noteAccess_after one.alone).trans ?_
  rw [set]

/-- A run ends as the one that sends texts, which ended as `r`: it goes on from there, with `text` in the line, or stops
with the same output. -/
def Follows (r : Except Signal Unit × Machine) (text : String) (run : Except Signal Unit × Machine) : Prop :=
  match r with
  | (.ok _, m) => run = (.ok (), lined m text)
  | (.error e, m) => ∃ store, run = (.error e, { m with store })

/-- `x` gives the text `a` to a line in the last cell: what the line sends and holds after it does not depend on the
machine. -/
def Adds (x : GetterCall → Ref → EvalM Unit) (a : String) : Prop :=
  ∀ text : String, ∃ (sent : List String) (text' : String), String.join sent ++ text' = text ++ a ∧
    ∀ call m, Writable m → Follows ((sendTexts sent).solo m) text' ((x call ⟨m.store.size, []⟩).solo (lined m text))

variable {x y : GetterCall → Ref → EvalM Unit} {a b : String}

theorem Adds.nothing : Adds (fun _ _ => pure ()) "" := fun text => ⟨[], text, by simp [String.join], fun _ _ _ => rfl⟩

theorem Adds.next (h : Adds x a) (h' : Adds y b) : Adds (fun call w => do x call w; y call w) (a ++ b) := by
  intro text
  obtain ⟨sent, text₁, e, run⟩ := h text
  obtain ⟨sent', text₂, e', run'⟩ := h' text₁
  refine ⟨sent ++ sent', text₂, by rw [String.join_append, String.append_assoc, e', ← String.append_assoc, e, String.append_assoc],
    fun call m one => ?_⟩
  have first := run call m one
  obtain ⟨-, cells, still⟩ := sendTexts_store sent m m.store
  replace still := still one
  rw [sendTexts_append, runReadBind, runReadBind]
  generalize (sendTexts sent).solo m = r at first cells still ⊢
  obtain ⟨r, m₁⟩ := r
  cases r with
  | error e =>
    obtain ⟨store, first⟩ := first
    rw [first]
    exact ⟨store, rfl⟩
  | ok _ =>
    rw [show (x call ⟨m.store.size, []⟩).solo (lined m text) = _ from first]
    dsimp only at cells still ⊢
    rw [← cells]
    exact run' call m₁ (still.resolve_right nofun)

/-- The loop over the values `vs`, each of which adds a text. -/
theorem Adds.each {α : Type} {f : α → GetterCall → Ref → EvalM Unit} {text : α → String} :
    ∀ vs : List α, (∀ v ∈ vs, Adds (f v) (text v)) →
      Adds (fun call w => vs.forM fun v => f v call w) (String.join (vs.map text))
  | [], _ => Adds.nothing
  | v :: vs, all => by
    have := (all v (.head _)).next (Adds.each vs fun u mem => all u (.tail _ mem))
    have eq : text v ++ String.join (vs.map text) = String.join ((v :: vs).map text) := by
      rw [← String.toList_inj]; simp [String.toList_join]
    rwa [eq] at this

theorem addsPieces (ps : List String) : Adds (fun call w => putPieces call w ps) (String.join ps) := by
  refine fun text => ⟨_, _, sentAll_join ps text, fun call m one => ?_⟩
  unfold putPieces
  rw [runReadBind, readLine one]
  have other : (lineName == bufferName) = false := by decide +kernel
  simp only [lineWriter, other, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, Int.toNat_natCast, linePieces_sent,
    bind_assoc, pure_bind]
  rw [runReadBind]
  obtain ⟨moved, cells, still⟩ := sendTexts_store (sentAll text ps).1 m (m.store.push (lineWriter 1 text))
  replace still := still one
  rw [lined, moved]
  generalize (sendTexts (sentAll text ps).1).solo m = r at cells still ⊢
  obtain ⟨r, m₁⟩ := r
  cases r with
  | error e => exact ⟨_, rfl⟩
  | ok _ =>
    dsimp only at cells still ⊢
    rw [← cells]
    exact writeLast (still.resolve_right nofun) text _

theorem Adds.of {x' : GetterCall → Ref → EvalM Unit} (h : Adds x a) (same : ∀ call w, x' call w = x call w) :
    Adds x' a := by rwa [show x' = x from funext fun c => funext fun w => same c w]

/-- A line is no buffer to open or close. -/
theorem addsOpen : Adds (fun _ w => openWriter w) "" := by
  refine fun text => ⟨[], text, by simp [String.join], fun _ m one => ?_⟩
  unfold openWriter
  change _ = _
  rw [runReadBind, readLine one]
  rfl

theorem addsClose : Adds (fun _ w => closeWriter w) "" := by
  refine fun text => ⟨[], text, by simp [String.join], fun _ m one => ?_⟩
  unfold closeWriter
  change _ = _
  rw [runReadBind, readLine one]
  rfl

end MojoGrimoire.Soundness.Ended
