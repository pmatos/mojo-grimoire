import MojoGrimoireProofs.Soundness.Ended.LineWriter

/-!
How `print` writes values that take no function of the program (`Flat`) and texts. Its line is in a new cell, and sends
its text in parts when it gets long. Joined, the parts are the texts of the values.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

/-! # Texts -/

/-- The pieces of a number without a point or an exponent join to its text. -/
theorem join_plain {text : String} (dot : '.' ∉ text.toList) (e : 'e' ∉ text.toList) : String.join (numberPieces text) = text := by
  unfold numberPieces
  split
  · simp
  · by_cases sign : text.startsWith "-" = true
    · have pre := String.startsWith_string_iff.mp sign
      obtain ⟨rest, eq⟩ := pre
      have digits : (text.drop 1).toString.toList = rest := by simp [← eq]
      have dot' : (text.drop 1).toString.contains '.' = false := by
        rw [String.contains_char_eq, digits]; simp; exact fun h => dot (by rw [← eq]; simp [h])
      have e' : (text.drop 1).toString.contains 'e' = false := by
        rw [String.contains_char_eq, digits]; simp; exact fun h => e (by rw [← eq]; simp [h])
      simp only [sign, ite_true, dot', e', Bool.or_false, Bool.false_eq_true, ite_false]
      rw [← String.toList_inj, String.toList_join, ← eq]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, digits]
      simp
    · have dot' : text.contains '.' = false := by rw [String.contains_char_eq]; simpa using dot
      have e' : text.contains 'e' = false := by rw [String.contains_char_eq]; simpa using e
      simp only [sign, dot', e', Bool.or_false, Bool.false_eq_true, ite_false]
      simp

/-- The pieces of an integer join to its text. -/
theorem join_int (n : Int) : String.join (numberPieces (toString n)) = toString n := by
  have digit : ∀ (m : Nat) (c : Char), c.isDigit = false → c ∉ Nat.toDigits 10 m := fun m c no mem => by
    rw [Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem] at no; cases no
  have none : ∀ c : Char, c.isDigit = false → c ≠ '-' → c ∉ (toString n).toList := by
    intro c no other
    cases n with
    | ofNat m => simpa [toString, Int.repr, Nat.repr] using digit m c no
    | negSucc m => simpa [toString, Int.repr, Nat.repr] using ⟨other, digit (m+1) c no⟩
  exact join_plain (none _ rfl (by decide)) (none _ rfl (by decide))

/-- The pieces of a value that holds no others join to its text. -/
theorem join_show {v : Value} (f : Flat v) (no : ∀ es c, v ≠ .list es c) : String.join v.pieces = v.show := by
  cases v with
  | int n => simpa [Value.pieces, Value.show] using join_int n
  | intLit n => simpa [Value.pieces, Value.show] using join_int _
  | list es c => exact absurd rfl (no es c)
  | _ => first | (simp [Flat] at f; done) | simp [Value.pieces, String.join]

/-- The first text, and then each other after a separator. -/
theorem intercalate_join (x : String) (xs : List String) :
    ", ".intercalate (x :: xs) = x ++ String.join (xs.map (", " ++ ·)) := by
  rw [← String.toList_inj, String.toList_intercalate, String.toList_append, String.toList_join]
  induction xs generalizing x with
  | nil => simp [List.intercalate]
  | cons y ys ih =>
    have next := ih y
    simp only [List.map_cons, List.intercalate, List.intersperse, List.flatten_cons, List.flatMap_cons, String.toList_append] at next ⊢
    rw [next, List.append_assoc]

/-- What a list writes for its `i`th element, `v`. -/
def element (p : Value × Nat) : String := (if p.2 > 0 then ", " else "") ++ p.1.show

theorem elements_join (vs : List Value) : String.join (vs.zipIdx.map element) = ", ".intercalate (vs.map Value.show) := by
  cases vs with
  | nil => rfl
  | cons v vs =>
    have rest : ∀ (vs : List Value) k, 0 < k → (vs.zipIdx k).map element = (vs.map Value.show).map (", " ++ ·) := by
      intro vs
      induction vs with
      | nil => intro _ _; rfl
      | cons v vs ih =>
        intro k pos
        rw [List.zipIdx_cons, List.map_cons, ih (k + 1) (Nat.succ_pos k)]
        simp [element, pos]
    rw [List.map_cons, intercalate_join, List.zipIdx_cons, List.map_cons, rest vs 1 (by decide)]
    rw [← String.toList_inj]
    simp [element, String.toList_join]

/-! # Values -/

/-- A flat value adds its text to a line. -/
theorem Flat.adds {v : Value} (f : Flat v) : Adds (fun call w => writeValue call w v) v.show := by
  by_cases is : ∃ es c, v = .list es c
  · obtain ⟨es, c, rfl⟩ := is
    have each : ∀ p ∈ es.toList.zipIdx.attach, Adds (fun call w => do
        if p.1.2 > 0 then putPieces call w [", "]
        writeValue call w p.1.1) (element p.1) := by
      rintro ⟨⟨v, i⟩, mem⟩ -
      have inside := List.fst_mem_of_mem_zipIdx mem
      have whole := ((Flat.list.mp f).2 v inside).adds
      by_cases first : i > 0
      · have := (addsPieces [", "]).next whole
        simpa only [element, first, ite_true, String.join, List.foldl_cons, List.foldl_nil, String.empty_append] using this
      · simpa only [element, first, ite_false, pure_bind, String.empty_append] using whole
    have shown : (es.toList.attach.map fun ⟨v, _⟩ => v.show) = es.toList.map Value.show := by
      rw [List.map_subtype (g := Value.show) fun _ _ => rfl, List.unattach_attach]
    have same : (es.toList.zipIdx.attach.map fun p => element p.1) = es.toList.zipIdx.map element := by
      rw [List.map_subtype (g := element) fun _ _ => rfl, List.unattach_attach]
    have all := addsOpen.next ((addsPieces ["["]).next ((Adds.each _ each).next
      ((addsPieces ["]"]).next addsClose)))
    have text : "" ++ (String.join ["["] ++ (String.join (es.toList.zipIdx.attach.map fun p => element p.1) ++
        (String.join ["]"] ++ ""))) = (Value.list es c).show := by
      rw [same, elements_join, Value.show, shown]
      simp [String.join, String.append_assoc]
    rw [text] at all
    exact all.of fun call w => by rw [writeValue]
  · have pieces := join_show f fun es c e => is ⟨es, c, e⟩
    rw [← pieces]
    refine (addsPieces v.pieces).of fun call w => ?_
    cases v with
    | list es c => exact absurd ⟨es, c, rfl⟩ is
    | _ => first | (simp [Flat] at f; done) | simp [writeValue]
termination_by sizeOf v
decreasing_by subst_vars; simp only [Value.list.sizeOf_spec]; have : sizeOf v < sizeOf es := Value.sizeOf_elem inside; omega

/-- What `print` is given to write: a text or a flat value. -/
def Writes (v : Value) : Prop := (∃ text, v = .string text) ∨ Flat v

theorem Writes.adds {v : Value} (h : Writes v) : Adds (fun call w => writeValue call w v) v.show := by
  rcases h with ⟨text, rfl⟩ | f
  · have := (addsPieces [text]).of (x' := fun call w => writeValue call w (.string text)) fun call w => by
      simp [writeValue, Value.pieces, Value.show]
    simpa [String.join, Value.show] using this
  · exact f.adds

/-- What is left in the cell of a line. -/
def lineLeft : Value := (lineWriter 1 "").blank

/-- Writing texts and flat values sends parts that join to their texts, and leaves the cell of the line. The run may
stop outside the subset where a part of a character waits on the output. -/
theorem lineSent {vs : List Value} (all : ∀ v ∈ vs, Writes v) :
    ∃ sent : List String, String.join sent = String.join (vs.map Value.show) ∧ ∀ (o : Array String) (y : Option System),
      (∃ output system, (NothingWaits y → output = o ++ sent.toArray ∧ system = y) ∧ (NothingLeft y → NothingLeft system) ∧
        ∀ call m, Writable m → m.output = o → m.system = y →
          (writeLine call 1 vs).solo m = (.ok (), { m with store := m.store.push lineLeft, output, system })) ∨
      ∃ w output system, ∀ call m, Writable m → m.output = o → m.system = y →
        ∃ store, (writeLine call 1 vs).solo m = (.error (.outside w), { m with store, output, system }) := by
  obtain ⟨sent, text, joined, run⟩ := Adds.each vs (fun v mem => (all v mem).adds) ""
  have whole : ∀ call m, Writable m → match (sendTexts (sent ++ if text.isEmpty then [] else [text])).solo m with
      | (.ok _, m') => (writeLine call 1 vs).solo m = (.ok (), { m' with store := m.store.push lineLeft })
      | (.error e, m') => ∃ store, (writeLine call 1 vs).solo m = (.error e, { m' with store }) := by
    intro call m one
    have start : (liftM (alloc (lineWriter 1 "")) : EvalM Ref).solo m = (.ok ⟨m.store.size, []⟩, lined m "") := by
      rw [runLift]; rfl
    have first := run call m one
    obtain ⟨-, cells, still⟩ := sendTexts_store sent m m.store
    replace still := still one
    unfold writeLine
    rw [runReadBind, start]
    simp only
    rw [runReadBind, sendTexts_append, runReadBind]
    generalize (sendTexts sent).solo m = r at first cells still ⊢
    obtain ⟨r, m₁⟩ := r
    cases r with
    | error e =>
      obtain ⟨store, first⟩ := first
      rw [first]
      exact ⟨store, rfl⟩
    | ok _ =>
      replace still : Writable m₁ := still.resolve_right nofun
      rw [show (vs.forM fun v => writeValue call ⟨m.store.size, []⟩ v).solo (lined m "") = _ from first]
      dsimp only at cells ⊢
      have took : (liftM (take ⟨m.store.size, []⟩) : EvalM Value).solo (lined m₁ text) =
          (.ok (lineWriter 1 text), { m₁ with store := m.store.push lineLeft }) := by
        rw [← cells]
        unfold take
        simp only [lift_bind, lift_pure]
        rw [runReadBind, readLine still]
        simp only
        rw [runReadBind, writeLast still]
        rfl
      rw [runReadBind, took]
      simp only [lineWriter]
      by_cases none : text.isEmpty = true
      · simp only [none, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]; rfl
      · simp only [none, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, sendTexts_one]
        have last := (sendTexts_store [text] m₁ (m.store.push lineLeft)).1
        rw [sendTexts_one] at last
        rw [last]
        generalize (writeText 1 text).solo m₁ = r
        obtain ⟨r, m₂⟩ := r
        cases r with
        | ok _ => rfl
        | error e => exact ⟨_, rfl⟩
  refine ⟨sent ++ if text.isEmpty then [] else [text], ?_, fun o y => ?_⟩
  · rw [String.join_append, flushed, joined, String.empty_append]
  rcases sendTexts_ends (sent ++ if text.isEmpty then [] else [text]) o y with ⟨output, system, plain, left, ends⟩ | ⟨w, output, system, -, ends⟩
  · refine .inl ⟨output, system, plain, left, fun call m one out sys => ?_⟩
    have := whole call m one
    rwa [ends m out sys] at this
  · refine .inr ⟨w, output, system, fun call m one out sys => ?_⟩
    have := whole call m one
    rwa [ends m out sys] at this

end MojoGrimoire.Soundness.Ended
