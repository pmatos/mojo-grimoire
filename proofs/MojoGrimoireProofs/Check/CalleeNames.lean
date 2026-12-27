import MojoGrimoireProofs.Check.EnvCases

/-!
Which names of callees are no internal name of an operation of the model. The
model names its own operations with a `$` in front, writes the turns of a
call's arguments behind a `#`, and names a method by its struct and a dot. A
name that a program can write for a function has none of these
(`plainName`), so it satisfies every condition of `OrdinaryCallee` but one: the
standard library takes some names first (`takenNames`). A call of a plain name
that the program declares finds that declaration, whatever the name, also when
the standard library has a function of that name (`unfitNames`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether `f` is a name that a program can give a function: it does not
start with the mark of an operation of the model or of a call's turns, and it
names no method of a struct and no origins. The index of an overload, as in `f$1`, is no
mark. -/
def plainName (f : Name) : Bool :=
  !f.startsWith "$" && !f.startsWith "#" && (calleeMethod f).isNone && !f.endsWith "}"

theorem plainName_parts {f : Name} (h : plainName f = true) :
    f.startsWith "$" = false ∧ f.startsWith "#" = false ∧ calleeMethod f = none ∧ f.endsWith "}" = false := by
  simpa [plainName, and_assoc] using h

/-- A name without the mark `$` starts with no longer mark. -/
theorem startsWith_unmarked {f p : String} (h : f.startsWith "$" = false) (mark : p.startsWith "$" = true) :
    f.startsWith p = false := by
  rw [String.startsWith_string_iff] at mark
  rw [String.startsWith_string_eq_false_iff] at h ⊢
  exact fun long => h (mark.trans long)

/-- A name without the mark `$` is no name that has it. -/
theorem ne_unmarked {f g : String} (h : f.startsWith "$" = false) (mark : g.startsWith "$" = true) :
    f ≠ g := by
  rintro rfl
  exact absurd mark (by simp [h])

/-- The text in front of a position after the start is not empty. -/
theorem extract_filled {s : String} {e : String.Pos.Raw} (filled : s ≠ "") (after : 0 < e.byteIdx) :
    String.Pos.Raw.extract s 0 e ≠ "" := by
  have chars : s.toList ≠ [] := by simpa using filled
  have ne : (0 : String.Pos.Raw) ≠ e := by rintro rfl; simp at after
  have pos : ¬ (0 : String.Pos.Raw).byteIdx ≥ e.byteIdx := Nat.not_le.mpr after
  show (if (0 : String.Pos.Raw).byteIdx ≥ e.byteIdx then "" else
    String.ofList (String.Pos.Raw.extract.go₁ s.toList 0 0 e)) ≠ ""
  rw [ite_eq_right pos]
  cases h : s.toList with
  | nil => exact absurd h chars
  | cons c cs => simp [String.Pos.Raw.extract.go₁, String.Pos.Raw.extract.go₂, ne]

/-- The split of a text at `$` keeps its first part, which has text once the
split is past the start. -/
theorem splitOnAux_filled {s : String} (filled : s ≠ "") {b i j : String.Pos.Raw} {r : List String}
    (start : j = 0) (h : (r ≠ [] ∧ r.getLast? ≠ some "") ∨ (r = [] ∧ b = 0 ∧ 0 < i.byteIdx)) :
    (String.splitOnAux s "$" b i j r).head? ≠ some "" := by
  fun_induction String.splitOnAux s "$" b i j r with
  | case1 b i j r ended r' =>
    subst r'
    rw [List.head?_reverse]
    rcases h with ⟨ne, last⟩ | ⟨rfl, rfl, pos⟩
    · cases r with
      | nil => exact absurd rfl ne
      | cons a r => simpa [List.getLast?_cons_cons] using last
    · simpa using extract_filled filled pos
  | case2 b i j r more same i' j' last ih =>
    subst start
    refine ih rfl (.inl ⟨by simp, ?_⟩)
    rcases h with ⟨ne, last⟩ | ⟨rfl, rfl, pos⟩
    · cases r with
      | nil => exact absurd rfl ne
      | cons a r => simpa [List.getLast?_cons_cons] using last
    · have back : 0 < (i'.unoffsetBy j').byteIdx := by
        have one : j'.byteIdx = 1 := by decide +kernel
        have size : i'.byteIdx = i.byteIdx + (i.get s).utf8Size := rfl
        have := (i.get s).utf8Size_pos
        simp only [String.Pos.Raw.byteIdx_unoffsetBy, one, size]
        omega
      simpa using extract_filled filled back
  | case3 b i j r more same i' j' last ih =>
    subst start
    exact absurd (by decide +kernel) last
  | case4 b i j r more other ih =>
    subst start
    refine ih rfl (h.imp id fun ⟨a, b, c⟩ => ⟨a, b, ?_⟩)
    exact Nat.lt_of_lt_of_le c (Nat.le_add_right _ _)

/-- A name without the mark `$` has text in front of the first `$` in it, if
there is one. -/
theorem splitOn_unmarked {f : String} (h : f.startsWith "$" = false) (a : String) (rest : List String) :
    f.splitOn "$" ≠ "" :: a :: rest := by
  intro eq
  have split : f.splitOn "$" = String.splitOnAux f "$" 0 0 0 [] := rfl
  rw [split] at eq
  by_cases filled : f = ""
  · subst filled
    rw [String.splitOnAux, ite_eq_left (show String.Pos.Raw.atEnd "" 0 = true by decide +kernel)] at eq
    simp at eq
  · have other : ¬ (String.Pos.Raw.get f 0 == String.Pos.Raw.get "$" 0) = true := by
      rw [String.startsWith_string_eq_false_iff] at h
      cases chars : f.toList with
      | nil => exact absurd (by simpa using chars) filled
      | cons c cs =>
        have first : String.Pos.Raw.get f 0 = c := by
          show String.Pos.Raw.utf8GetAux f.toList 0 0 = c
          simp [chars, String.Pos.Raw.utf8GetAux]
        have dollar : String.Pos.Raw.get "$" 0 = '$' := by decide +kernel
        rw [first, dollar]
        intro same
        refine h ?_
        rw [chars, beq_iff_eq.mp same]
        exact ⟨cs, rfl⟩
    have more : ¬ String.Pos.Raw.atEnd f 0 = true := by
      simpa [String.Pos.Raw.atEnd] using filled
    rw [String.splitOnAux, ite_eq_right more, ite_eq_right other] at eq
    refine splitOnAux_filled filled rfl (.inr ⟨rfl, rfl, ?_⟩) (by rw [eq]; rfl)
    exact Nat.lt_of_lt_of_le (Char.utf8Size_pos _) (Nat.le_add_left _ _)

/-- The text in front of a position is empty or starts as the whole does. -/
theorem extract_first (s : String) (e : String.Pos.Raw) :
    String.Pos.Raw.extract s 0 e = "" ∨ (String.Pos.Raw.extract s 0 e).toList.head? = s.toList.head? := by
  show (if (0 : String.Pos.Raw).byteIdx ≥ e.byteIdx then "" else String.ofList (String.Pos.Raw.extract.go₁ s.toList 0 0 e)) = "" ∨
    (if (0 : String.Pos.Raw).byteIdx ≥ e.byteIdx then "" else
      String.ofList (String.Pos.Raw.extract.go₁ s.toList 0 0 e)).toList.head? = s.toList.head?
  split
  · exact .inl rfl
  · rename_i pos
    have ne : (0 : String.Pos.Raw) ≠ e := by rintro rfl; simp at pos
    cases s.toList with
    | nil => exact .inl rfl
    | cons c cs => exact .inr (by simp [String.Pos.Raw.extract.go₁, String.Pos.Raw.extract.go₂, ne])

/-- The first part of a split text is empty or starts as the text does. -/
theorem splitOnAux_first {s sep : String} {b i j : String.Pos.Raw} {r : List String}
    (h : (∃ a, r.getLast? = some a ∧ (a = "" ∨ a.toList.head? = s.toList.head?)) ∨ r = [] ∧ b = 0) {a : String}
    (first : (String.splitOnAux s sep b i j r).head? = some a) : a = "" ∨ a.toList.head? = s.toList.head? := by
  have next {b e : String.Pos.Raw} {r : List String}
      (h : (∃ a, r.getLast? = some a ∧ (a = "" ∨ a.toList.head? = s.toList.head?)) ∨ r = [] ∧ b = 0) :
      ∃ a, (String.Pos.Raw.extract s b e :: r).getLast? = some a ∧ (a = "" ∨ a.toList.head? = s.toList.head?) := by
    rcases h with ⟨a, last, h⟩ | ⟨rfl, rfl⟩
    · cases r with
      | nil => cases last
      | cons c r => exact ⟨a, by simpa [List.getLast?_cons_cons] using last, h⟩
    · exact ⟨_, rfl, extract_first s e⟩
  fun_induction String.splitOnAux s sep b i j r with
  | case1 b i j r ended r' =>
    subst r'
    rw [List.head?_reverse] at first
    obtain ⟨c, last, h⟩ := next (e := i) h
    rw [last] at first
    cases first
    exact h
  | case2 b i j r more same i' j' last ih => exact ih (.inl (next h)) first
  | case3 b i j r more same i' j' last ih => exact ih h first
  | case4 b i j r more other ih => exact ih h first

/-- A name without the mark `$` stands for no fault of a pattern. -/
theorem caseFault_unmarked {f : String} (h : f.startsWith "$" = false) : caseFault? f = none := by
  have no (rest : List String) : f.splitOn "/" ≠ "$reject" :: rest := by
    intro eq
    have split : f.splitOn "/" = String.splitOnAux f "/" 0 0 0 [] := rfl
    rcases splitOnAux_first (.inr ⟨rfl, rfl⟩) (by rw [← split, eq]; rfl) with e | e
    · simp at e
    · rw [String.startsWith_string_eq_false_iff] at h
      cases chars : f.toList with
      | nil => rw [chars] at e; simp at e
      | cons c cs =>
        rw [chars] at e
        have e : '$' = c := by simpa using e
        exact h (by rw [chars, ← e]; exact ⟨cs, rfl⟩)
  unfold caseFault?
  split <;> first | exact absurd ‹_› (no _) | rfl

/-- A name without the mark `$` is no use of a trait that a type lacks. -/
theorem lackedTrait_unmarked {f : String} (h : f.startsWith "$" = false) : lackedTrait? f = none := by
  unfold lackedTrait?
  cases eq : f.dropPrefix? "$lacks$" with
  | none => rfl
  | some r =>
    have whole := String.eq_append_of_dropPrefix?_string_eq_some eq
    rw [String.startsWith_string_eq_false_iff] at h
    exact absurd ⟨"lacks$".toList ++ r.copy.toList, by rw [whole]; simp⟩ h

/-- A plain name is no internal name of an operation of the model: it
satisfies each condition of `OrdinaryCallee` but `standard`. -/
theorem plainName_external {f : Name} (h : plainName f = true) :
    stringOp f = none ∧ numInPlaceSig f = none ∧ (hashSig f <|> tableSig f <|> numberSig f <|> inputSig f <|> systemSig f) = none ∧
      (f == tupleCall || f == dictCall) = false ∧ (f == fromAddress) = false ∧ (f == noneCall) = false ∧ VectorCall.ofName? f = none ∧ (f == isCall) = false ∧
      (f == isNotCall) = false ∧ misbinding? f = none ∧ missingInPlace f = none ∧ unmetMethod? f = none ∧ (f == setCall) = false ∧
      (f == inCall || f == notInCall) = false ∧ (f == chainMisfit) = false ∧
      (f == fallsCall) = false ∧ lackedTrait? f = none ∧ caseFault? f = none ∧
      f.startsWith "#" = false := by
  obtain ⟨dollar, turns, -, -⟩ := plainName_parts h
  have marked {p : String} (mark : p.startsWith "$" = true) := startsWith_unmarked dollar mark
  have other {g : String} (mark : g.startsWith "$" = true) := ne_unmarked dollar mark
  have text : stringMethod f = none := by simp only [stringMethod, marked (p := "$String") (by decide +kernel)]; rfl
  have inPlace : numInPlaceOp f = none := by
    unfold numInPlaceOp
    split
    · next eq => exact absurd eq (splitOn_unmarked dollar _ _)
    · rfl
  have number : numberCall? f = none := by
    simp only [numberCall?, marked (p := "$number$") (by decide +kernel)]; rfl
  have foreign : foreignSig f = none := by
    simp only [foreignSig, beq_eq_false_iff_ne.mpr (other (g := literalForeign) (by decide +kernel)),
      beq_eq_false_iff_ne.mpr (other (g := foreignLength) (by decide +kernel)),
      beq_eq_false_iff_ne.mpr (other (g := foreignString) (by decide +kernel)),
      beq_eq_false_iff_ne.mpr (other (g := foreignRepr) (by decide +kernel)),
      beq_eq_false_iff_ne.mpr (other (g := foreignSame) (by decide +kernel)), Bool.or_self, Bool.false_eq_true, ite_false]
    split <;> first | exact absurd dollar (by decide +kernel) | rfl
  have input : inputSig f = none := by
    unfold inputSig
    split <;> first | exact absurd dollar (by decide +kernel) | rfl | exact foreign
  have system : systemSig f = none := by
    simp only [systemSig, systemCall?, marked (p := "$system$") (by decide +kernel)]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, lackedTrait_unmarked dollar, caseFault_unmarked dollar, turns⟩
  · simp [stringOp, text]
  · simp [numInPlaceSig, inPlace]
  · simp [hashSig, tableSig, numberSig, number, input, system, dollar, marked (p := "$hash") (by decide +kernel)]
  · simp [other (g := tupleCall) (by decide +kernel), other (g := dictCall) (by decide +kernel)]
  · simp [other (g := fromAddress) (by decide +kernel)]
  · simp [other (g := noneCall) (by decide +kernel)]
  · simp [VectorCall.ofName?, marked (p := vectorPrefix) (by decide +kernel), guard, failure]
  · simp [other (g := isCall) (by decide +kernel)]
  · simp [other (g := isNotCall) (by decide +kernel)]
  · simp [misbinding?, dollar]
  · simp [missingInPlace, other (g := textMulInPlace true) (by decide +kernel),
      other (g := textMulInPlace false) (by decide +kernel)]
  · simp only [unmetMethod?, List.findSome?, marked (p := "$unmet ") (by decide +kernel),
      marked (p := "$unproven ") (by decide +kernel), Bool.false_eq_true, ite_false]
  · simp [other (g := setCall) (by decide +kernel)]
  · simp [other (g := inCall) (by decide +kernel), other (g := notInCall) (by decide +kernel)]
  · simp [other (g := chainMisfit) (by decide +kernel)]
  · simp [other (g := fallsCall) (by decide +kernel)]

/-- The names of the standard library that the checker and the interpreter take
before they look for a function of the program. -/
def takenNames : List Name := ["String", "range", "iter", "next", "Error"]

/-- A plain name is an ordinary callee, unless the standard library takes it
first. -/
theorem ordinary_of_plainName {f : Name} (h : plainName f = true) (free : f ∉ takenNames) : OrdinaryCallee f := by
  obtain ⟨a, b, c, d, ad, e, v, i, j, k, l, m, o, p, q, x, z, y, n⟩ := plainName_external h
  have dollar := (plainName_parts h).1
  have marked {p : String} (mark : p.startsWith "$" = true) := startsWith_unmarked dollar mark
  have other {g : String} (mark : g.startsWith "$" = true) := ne_unmarked dollar mark
  refine ⟨a, b, c, d, ad, e, v, i, j, k, l, m, o, p, q, x, z, y, n, (plainName_parts h).2.2.1, ?_, ?_, ?_, ?_,
    marked (p := "$gather ") (by decide +kernel),
    by simp [isCopyMaker, isGiver, marked (p := "$copied[") (by decide +kernel), marked (p := "$given[") (by decide +kernel)], (plainName_parts h).2.2.2, ?_, by simp [libraryFunction?, dollar, guard, failure],
    marked (p := "$constant ") (by decide +kernel)⟩
  · simp only [stringMethod, marked (p := "$String") (by decide +kernel)]; rfl
  · simp only [takenNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at free
    simp [standardCall, free, other (g := "$broken") (by decide +kernel), other (g := "$typeMissing") (by decide +kernel),
      other (g := "$var") (by decide +kernel), other (g := "$ref") (by decide +kernel), other (g := "$elements") (by decide +kernel),
      other (g := "$catch") (by decide +kernel), other (g := "$throw") (by decide +kernel), other (g := "$unhandled") (by decide +kernel),
      other (g := "$noCommon") (by decide +kernel), other (g := "$misraised") (by decide +kernel),
      other (g := "$caught") (by decide +kernel), other (g := "$raise") (by decide +kernel),
      other (g := "$String$write") (by decide +kernel), other (g := "$success") (by decide +kernel),
      other (g := "$leaving") (by decide +kernel), other (g := rangeMore) (by decide +kernel),
      other (g := rangeNext) (by decide +kernel), other (g := stringWriteAll) (by decide +kernel),
      other (g := stringWritePart) (by decide +kernel), other (g := stringWriteRepr) (by decide +kernel),
      other (g := stringWriteOpen) (by decide +kernel), other (g := stringWriteClose) (by decide +kernel),
      other (g := exponentCall) (by decide +kernel)]
  · simp [other (g := "$finally") (by decide +kernel), other (g := "$try") (by decide +kernel),
      other (g := "$cases") (by decide +kernel)]
  · simp [stringLiteralCall, literalOperatorCall, marked (p := "$StringLiteral$") (by decide +kernel),
      marked (p := "$StringLiteralOp$") (by decide +kernel)]
  · simp only [pickArg?, List.findSome?, marked (p := pickMark false) (by decide +kernel),
      marked (p := pickMark true) (by decide +kernel), Bool.false_and, Bool.false_eq_true, ite_false]

/-- The functions of the standard library that a call finds with a signature
of their own, when the program declares none of that name. -/
def unfitNames : List Name := ["abs", "divmod", "swap", "deinit", "chr", "hash", "dealloc", "count", "repeat"]

/-- A plain name has a signature of its own only when it is one of
`unfitNames`. -/
theorem unfitSig_plain {f : Name} (h : plainName f = true) (other : f ∉ unfitNames) : unfitSig f = none := by
  have misfit := startsWith_unmarked (plainName_parts h).1 (p := misfitMark) (by decide +kernel)
  simp only [unfitNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
  unfold unfitSig
  split
  · exact absurd rfl other.1
  · exact absurd rfl other.2.1
  · exact absurd rfl other.2.2.1
  · exact absurd rfl other.2.2.2.1
  · exact absurd rfl other.2.2.2.2.1
  · exact absurd rfl other.2.2.2.2.2.1
  · exact absurd rfl other.2.2.2.2.2.2.1
  · exact absurd rfl other.2.2.2.2.2.2.2.1
  · exact absurd rfl other.2.2.2.2.2.2.2.2
  · simp [misfit]

/-- A plain name takes no exponent of an in-place power. -/
theorem exponentSig_plain {f : Name} (h : plainName f = true) : exponentSig f = none := by
  simp [exponentSig, ne_unmarked (plainName_parts h).1 (g := exponentCall) (by decide +kernel)]

/-- A call of a plain name that names no struct finds the function that the
program declares under it, even when the standard library has one of the same
name. -/
theorem callSig_plain {prog : Program} {f : Name} {fd : FunDecl} (h : plainName f = true)
    (noStruct : findStruct prog f = none) (found : findFun prog f = some fd) :
    callSig prog f = .ok (funSig fd false) := by
  obtain ⟨a, b, c, d, ad, e, v, i, j, k, l, m, o, p, q, x, z, y, n⟩ := plainName_external h
  have method := (plainName_parts h).2.2.1
  have string : stringSig f = none := by simp [stringSig, a]
  replace v : vectorSig f = none := by simp [vectorSig, v]
  have struct : calleeStruct prog f = none := by simp [calleeStruct, n, noStruct]
  have exponent := exponentSig_plain h
  simp only [callSig, string, exponent, b, show (Option.none <|> Option.none : Option Signature) = Option.none from rfl, c, d, ad, e, v, i, j, k, l, m, o, p, q, x, z, y, Option.isSome_none, Bool.or_false, struct, findCallee, found, method, Bool.false_eq_true, ite_false]
  rfl

/-- A call of a plain name that the program declares neither for a struct nor
for a function has a signature only when it is one of `unfitNames`. The
checker takes `len` and `print` before it asks for a signature. -/
theorem callSig_undeclared {prog : Program} {f : Name} {sig : Signature} (h : plainName f = true)
    (noStruct : findStruct prog f = none) (missing : findFun prog f = none) (accepted : callSig prog f = .ok sig) :
    f ∈ unfitNames := by
  obtain ⟨a, b, c, d, ad, e, v, i, j, k, l, m, o, p, q, x, z, y, n⟩ := plainName_external h
  have method := (plainName_parts h).2.2.1
  have string : stringSig f = none := by simp [stringSig, a]
  replace v : vectorSig f = none := by simp [vectorSig, v]
  have struct : calleeStruct prog f = none := by simp [calleeStruct, n, noStruct]
  have exponent := exponentSig_plain h
  refine Decidable.byContradiction fun other => ?_
  simp only [callSig, string, exponent, b, show (Option.none <|> Option.none : Option Signature) = Option.none from rfl, c, d, ad, e, v, i, j, k, l, m, o, p, q, x, z, y, Option.isSome_none, Bool.or_false, struct, findCallee, missing, method, unfitSig_plain h other,
    Bool.false_eq_true, ite_false] at accepted
  repeat' split at accepted
  all_goals first | cases accepted | (simp at accepted)

end MojoGrimoire.Check
