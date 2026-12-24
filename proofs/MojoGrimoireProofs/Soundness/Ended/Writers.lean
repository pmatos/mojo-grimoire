import MojoGrimoireProofs.Soundness.Ended.Sequences

/-!
How a value that takes no function of the program (`Flat`) writes itself: a new
writer that is no `String` holds its text in the end, in a new cell, which then
holds nothing that can be read.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h : Held} {env : Env}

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

/-! # Writing to a writer in the last cell -/

/-- The store with one more cell, which holds `v`. -/
def St.more (s : St) (v : Value) : St := { s with store := s.store.push v }

/-- The last cell of `s.more v`. -/
def St.last (s : St) : Ref := ⟨s.store.size, []⟩

theorem more_set (s : St) (v w : Value) :
    ({ s.more v with store := (s.more v).store.set! s.last.loc w } : St) = s.more w := by
  have : (s.store.push v).set! s.store.size w = s.store.push w := by
    apply Array.ext'
    simp
  simp only [St.more, St.last, this]

theorem more_cell (s : St) (v : Value) : (s.more v).store[s.last.loc]? = some v := by simp [St.more, St.last]

theorem sureLast (whole : v.initialized = true) : Sure T (readRef S.last) (S.more v) v (S.more v) :=
  sureRead (detInspect rfl (more_cell S v)) whole true

theorem surePut (v w : Value) : Sure T (writeRef S.last w) (S.more v) () (S.more w) := by
  have := detWrite (T := T) (r := S.last) rfl (more_cell S v) w
  rwa [more_set] at this

/-- A writer that is no `String`, which holds `text`. -/
def buffer (text : String) (n : Int) : Value := .struct bufferName [("text", .string text), ("open", .int n)]

theorem buffer_whole (text : String) (n : Int) : (buffer text n).initialized = true := by
  simp [buffer, Value.initialized, Value.initializedFields]

theorem sureOpen (text : String) (n : Int) : Sure T (openWriter S.last) (S.more (buffer text n)) () (S.more (buffer text (n + 1))) := by
  unfold openWriter
  refine (sureLast (buffer_whole text n)).bind ?_
  simp only [buffer, beq_self_eq_true, ite_true]
  exact surePut _ _

theorem sureClose (text : String) {n : Int} (pos : 0 < n) :
    Sure T (closeWriter S.last) (S.more (buffer text (n + 1))) () (S.more (buffer text n)) := by
  unfold closeWriter
  refine (sureLast (buffer_whole text _)).bind ?_
  have more : (n + 1 == 1) = false := by simp; omega
  have back : n + 1 - 1 = n := by omega
  simp only [buffer, beq_self_eq_true, ite_true, more, back, Bool.false_eq_true, ite_false]
  exact surePut _ _

theorem surePieces (call : GetterCall) (text : String) (n : Int) (ps : List String) :
    Sure T (putPieces call S.last ps) (S.more (buffer text n)) () (S.more (buffer (text ++ String.join ps) n)) := by
  unfold putPieces
  refine (sureLast (buffer_whole text n)).bind ?_
  simp only [buffer, beq_self_eq_true, ite_true]
  exact surePut _ _

/-- A flat value adds its text to a writer that is no `String`. -/
theorem Flat.writes {v : Value} (f : Flat v) (call : GetterCall) (text : String) {n : Int} (pos : 0 < n) :
    Sure T (writeValue call S.last v) (S.more (buffer text n)) () (S.more (buffer (text ++ v.show) n)) := by
  by_cases is : ∃ es c, v = .list es c
  · obtain ⟨es, c, rfl⟩ := is
    have each : ∀ v ∈ es.toList, ∀ text, Sure T (writeValue call S.last v) (S.more (buffer text (n + 1))) ()
        (S.more (buffer (text ++ v.show) (n + 1))) := fun v mem text =>
      ((Flat.list.mp f).2 v mem).writes call text (by omega)
    have loop : ∀ (us : List { p // p ∈ es.toList.zipIdx }) (text : String),
        Sure T (us.forM fun ⟨(v, i), _⟩ => do
          if i > 0 then putPieces call S.last [", "]
          writeValue call S.last v) (S.more (buffer text (n + 1))) ()
          (S.more (buffer (text ++ String.join (us.map fun p => element p.1)) (n + 1))) := by
      intro us
      induction us with
      | nil => intro text; simpa [String.join] using Sure.pure
      | cons u us ih =>
        intro text
        obtain ⟨⟨v, i⟩, mem⟩ := u
        have whole := each v (List.fst_mem_of_mem_zipIdx mem)
        have next := ih (text ++ element (v, i))
        have joined : text ++ element (v, i) ++ String.join (us.map fun p => element p.1) =
            text ++ String.join ((⟨(v, i), mem⟩ :: us).map fun p => element p.1) := by
          rw [← String.toList_inj]; simp [String.toList_join]
        rw [joined] at next
        refine Sure.bind (a := ()) (s' := S.more (buffer (text ++ element (v, i)) (n + 1))) ?_ next
        by_cases first : i > 0
        · simp only [first, ite_true]
          refine (surePieces call text (n + 1) [", "]).bind ?_
          have := whole (text ++ String.join [", "])
          have eq : text ++ String.join [", "] ++ v.show = text ++ element (v, i) := by
            simp [element, first, String.join, String.append_assoc]
          rwa [eq] at this
        · simp only [first, ite_false]
          have := whole text
          have eq : text ++ v.show = text ++ element (v, i) := by simp [element, first]
          rwa [eq] at this
    have all : text ++ String.join ["["] ++ String.join (es.toList.zipIdx.attach.map fun p => element p.1) ++ String.join ["]"] =
        text ++ (Value.list es c).show := by
      have same : (es.toList.zipIdx.attach.map fun p => element p.1) = es.toList.zipIdx.map element := by
        rw [List.map_subtype (g := element) fun _ _ => rfl, List.unattach_attach]
      have shown : (es.toList.attach.map fun ⟨v, _⟩ => v.show) = es.toList.map Value.show := by
        rw [List.map_subtype (g := Value.show) fun _ _ => rfl, List.unattach_attach]
      rw [same, elements_join, Value.show, shown]
      simp [String.join, String.append_assoc]
    rw [writeValue]
    refine (sureOpen text n).bind ((surePieces call text (n + 1) ["["]).bind ((loop _ _).bind ((surePieces call _ _ ["]"]).bind ?_)))
    rw [all]
    exact sureClose _ pos
  · have pieces := join_show f fun es c e => is ⟨es, c, e⟩
    have plain : writeValue call S.last v = putPieces call S.last v.pieces := by
      cases v with
      | list es c => exact absurd ⟨es, c, rfl⟩ is
      | _ => first | (simp [Flat] at f; done) | simp [writeValue]
    rw [plain, ← pieces]
    exact surePieces call text n _
termination_by sizeOf v
decreasing_by subst_vars; simp only [Value.list.sizeOf_spec]; have := Value.sizeOf_elem mem; omega

/-- The text of a flat value is what it shows. A list leaves the cell of its writer. -/
theorem Flat.writtenText {v : Value} (f : Flat v) : (∀ call, writtenText call .buffer v = pure v.show) ∨
    ∃ w, isStruct w = true ∧ ∀ (T : Thunk (List Name)) (S : St) call, Sure T (writtenText call .buffer v) S v.show (S.more w) := by
  cases v with
  | list es c =>
    refine .inr ⟨(buffer (Value.list es c).show 1).blank, rfl, fun T S call => ?_⟩
    unfold Interp.writtenText collected
    refine (detAlloc _).bind ((f.writes (S := S) call "" (n := 1) (by decide)).bind ?_)
    rw [String.empty_append]
    unfold take
    simp only [lift_bind, lift_pure]
    refine Sure.bind (a := buffer (Value.list es c).show 1) (s' := S.more (buffer (Value.list es c).show 1).blank)
      ((sureLast (buffer_whole _ _)).bind ((surePut _ _).bind .pure)) ?_
    exact .pure
  | _ => first | (simp [Flat] at f; done) | exact .inl fun _ => rfl

/-- Both runs write a flat value alike. -/
theorem simText (f : Flat v) (g : Good s S) (sc : Scope s.store S.store h env) (call : GetterCall) (call' : Nat → GetterCall) :
    Sim t T (writtenText call .buffer v) (fun N => writtenText (call' N) .buffer v) s S fun a A s' S' =>
      a = v.show ∧ A = v.show ∧ Moves h h env s.store S.store s'.store S'.store := by
  rcases f.writtenText with same | ⟨w, is, sure⟩
  · simp only [same]
    exact .pure g ⟨rfl, rfl, .refl sc⟩
  · have blank : isStruct w = false → Plain w := fun no => by rw [is] at no; cases no
    refine Sim.apart (P := fun a s' => a = v.show ∧ s' = s.more w) (sure t s call).own
      ⟨0, fun N D _ _ => sure T S (call' N) D⟩ fun a st e => ?_
    obtain ⟨rfl, e⟩ := e
    cases (congrArg St.store e : st = _)
    exact ⟨g.push blank blank, rfl, rfl, push_moves g sc w w⟩

end MojoGrimoire.Soundness.Ended
