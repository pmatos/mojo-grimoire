import MojoGrimoire.Elab.LiveSummary

/-!
The summaries of single statements (`MojoGrimoire.Elab.LiveSummary`): a
simple statement, an `if` from those of its branches, and a loop from that
of its body. A slot that dies holds its assigned parts until then, so each
summary also finds live the parts below a slot that dies at the statement,
as `heldBy` does.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

namespace LiveSum

/-- Strict prefixes of a path. -/
def strictPrefixes : Path → List Path
  | [] => []
  | f :: rest => [] :: (strictPrefixes rest).map (f :: ·)

/-- The strict prefixes of a path are the prefixes that differ from it. -/
theorem mem_strictPrefixes : ∀ (a b : Path), a ∈ strictPrefixes b ↔ a.isPrefixOf b = true ∧ a ≠ b
  | a, [] => by cases a <;> simp [strictPrefixes]
  | [], _ :: _ => by simp [strictPrefixes, List.isPrefixOf]
  | f :: a, g :: b => by
    have ih := mem_strictPrefixes a b
    simp only [strictPrefixes, List.mem_cons, List.mem_map, List.isPrefixOf, Bool.and_eq_true,
      beq_iff_eq, ne_eq, List.cons.injEq, reduceCtorEq, false_or]
    grind

/-- A place is strictly above `q` when it lies in its variable at a strict prefix of its path. -/
theorem belowPlace_iff (d q : Place) :
    belowPlace d q = true ↔ ∃ a ∈ strictPrefixes (splitPlace q).2, splitPlace d = ((splitPlace q).1, a) := by
  unfold belowPlace
  obtain ⟨x, a⟩ := splitPlace d
  obtain ⟨y, b⟩ := splitPlace q
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Prod.mk.injEq, mem_strictPrefixes]
  grind

/-- Some place of `after` outside `known` is strictly above `q`. -/
def aboveOutside (q : Place) (known : List Place) : LiveFm :=
  .any ((strictPrefixes (splitPlace q).2).map fun a => .atom (.other (splitPlace q).1 a known))

/-- `aboveOutside` holds when a place live after and outside `known` is strictly above `q`. -/
theorem aboveOutside_eval (q : Place) (known A : List Place) :
    (aboveOutside q known).eval A = A.any fun d => belowPlace d q && !known.contains d := by
  apply Bool.eq_iff_iff.mpr
  simp only [aboveOutside, LiveFm.eval, LiveFm.any_evalBy, List.any_map, Function.comp_def,
    LiveFm.atom_evalBy, LiveAtom.eval, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', belowPlace_iff]
  grind

/-- Whether a slot that dies, as `dies` says, lies strictly above `q`: one of the places `ps`, or,
where `rest` holds, a place live after outside them. -/
def heldBelow (ps : List Place) (dies : Place → LiveFm) (rest : Bool) (q : Place) : LiveFm :=
  .disj (.any ((ps.filter (belowPlace · q)).map dies)) (if rest then aboveOutside q ps else .lit false)

/-- `heldBelow` holds when a slot that dies is strictly above `q`. -/
theorem heldBelow_eval {L A ps : List Place} {dies : Place → LiveFm} {rest : Bool} {m : Place → Bool}
    (hL : ∀ d, L.contains d = m d) (hin : ∀ d, ps.contains d = true → m d = (dies d).eval A)
    (hout : ∀ d, ps.contains d = false → m d = (rest && A.contains d)) (q : Place) :
    L.any (belowPlace · q) = (heldBelow ps dies rest q).eval A := by
  have hL' : ∀ d, d ∈ L ↔ m d = true := fun d => by rw [← List.contains_iff_mem, hL]
  have hab : (if rest = true then aboveOutside q ps else LiveFm.lit false).eval A =
      (rest && A.any fun d => belowPlace d q && !ps.contains d) := by
    cases rest
    · rfl
    · exact aboveOutside_eval q ps A
  apply Bool.eq_iff_iff.mpr
  simp only [heldBelow, LiveFm.eval_disj, LiveFm.eval_any, hab, Bool.or_eq_true, List.any_map,
    Function.comp_def, List.any_eq_true, List.mem_filter, hL', Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨d, hm, hb⟩
    cases hp : ps.contains d
    · rw [hout d hp, Bool.and_eq_true] at hm
      exact Or.inr ⟨hm.1, d, List.contains_iff_mem.mp hm.2, hb, hp⟩
    · exact Or.inl ⟨d, ⟨List.contains_iff_mem.mp hp, hb⟩, by rw [← hin d hp]; exact hm⟩
  · rintro (⟨d, ⟨hp, hb⟩, he⟩ | ⟨hr, d, hd, hb, hp⟩)
    · exact ⟨d, by rw [hin d (List.contains_iff_mem.mpr hp)]; exact he, hb⟩
    · exact ⟨d, by rw [hout d hp, hr, List.contains_iff_mem.mpr hd]; rfl, hb⟩

/-- `heldBelow` for an assigned part `q` that `defined` leaves out. -/
def heldFm (sl : Slots) (defined ps : List Place) (dies : Place → LiveFm) (rest : Bool) (q : Place) : LiveFm :=
  if sl.parts.contains q && !defined.contains q then heldBelow ps dies rest q else .lit false

/-- `heldFm` holds of the parts that `heldBy` gives. -/
theorem heldBy_eval {sl : Slots} {defined L A ps : List Place} {dies : Place → LiveFm} {rest : Bool}
    {m : Place → Bool} (hL : ∀ d, L.contains d = m d)
    (hin : ∀ d, ps.contains d = true → m d = (dies d).eval A)
    (hout : ∀ d, ps.contains d = false → m d = (rest && A.contains d)) (q : Place) :
    (heldBy sl L defined).contains q = (heldFm sl defined ps dies rest q).eval A := by
  rw [contains_heldBy, heldFm, heldBelow_eval hL hin hout]
  cases sl.parts.contains q && !defined.contains q <;> rfl

/-- The summary of `union (withHeld sl live after D) extra`, where `live` holds `U` and what
`after` holds outside `K`: a simple statement's. -/
def simple (sl : Slots) (U K D extra : List Place) : LiveSum :=
  rebase (build (union (union (union U K) sl.parts) extra) (fun s =>
    .disj (.lit (U.contains s || extra.contains s))
      (.disj (.conj (.atom (.mem s)) (.lit !K.contains s))
        (heldFm sl D U (fun d => .neg (.atom (.mem d))) false s))) true)

/-- The places that `simple` finds live are those live before a simple statement. -/
theorem simple_mem (sl : Slots) (U K D extra : List Place) {live A : List Place}
    (hlive : ∀ d, live.contains d = (U.contains d || (A.contains d && !K.contains d))) (q : Place) :
    (union (withHeld sl live A D) extra).contains q = (simple sl U K D extra).mem A q := by
  have hh := heldBy_eval (sl := sl) (defined := D) (L := diff live A) (A := A) (ps := U)
    (dies := fun d => .neg (.atom (.mem d))) (rest := false) (m := fun d => U.contains d && !A.contains d)
    (fun d => by rw [contains_diff, hlive]; cases U.contains d <;> cases A.contains d <;> simp)
    (fun d h => by simp only [h, Bool.true_and, LiveFm.eval_neg, LiveFm.eval_atom, LiveAtom.eval_mem])
    (fun d h => by simp only [h, Bool.false_and]) q
  rw [simple, rebase_mem, build_mem, withHeld, contains_union, contains_union, hh, hlive]
  cases hps : (union (union (union U K) sl.parts) extra).contains q
  · simp only [contains_union, Bool.or_eq_false_iff] at hps
    simp only [hps, heldFm, Bool.false_and, Bool.false_or, Bool.not_false, Bool.and_true,
      ↓reduceIte, Bool.false_eq_true, LiveFm.eval_lit, Bool.or_false, Bool.true_and]
  · simp only [↓reduceIte, LiveFm.eval_disj, LiveFm.eval_lit, LiveFm.eval_conj, LiveFm.eval_atom,
      LiveAtom.eval_mem]
    cases U.contains q <;> cases extra.contains q <;> cases A.contains q <;> cases K.contains q <;>
      simp

/-- The summary of an `if` whose test uses `uc` and whose branches have the summaries `Sa` and `Sb`. -/
def ifSum (sl : Slots) (uc : List Place) (Sa Sb : LiveSum) : LiveSum :=
  let T := union uc (union Sa.places Sb.places)
  let live (d : Place) : LiveFm := .disj (.lit (uc.contains d)) (.disj (Sa.fm d) (Sb.fm d))
  let dies (d : Place) : LiveFm := .conj (live d) (.disj (.neg (Sa.fm d)) (.neg (Sb.fm d)))
  rebase (build (union T sl.parts) (fun s => .disj (live s) (heldFm sl [] T dies (Sa.keep != Sb.keep) s))
    (Sa.keep || Sb.keep))

/-- `ifSum` finds live the slots live before an `if`. -/
theorem ifSum_mem (sl : Slots) (uc : List Place) (Sa Sb : LiveSum) {A yes no : List Place}
    (hy : ∀ d, yes.contains d = Sa.mem A d) (hn : ∀ d, no.contains d = Sb.mem A d) (q : Place) :
    (let live := union uc (union yes no)
     union live (heldBy sl (union (diff live yes) (diff live no)) [])).contains q =
      (ifSum sl uc Sa Sb).mem A q := by
  let T := union uc (union Sa.places Sb.places)
  have hlive : ∀ d, (union uc (union yes no)).contains d = (uc.contains d || Sa.mem A d || Sb.mem A d) :=
    fun d => by rw [contains_union, contains_union, hy, hn, Bool.or_assoc]
  have hh := heldBy_eval (sl := sl) (defined := []) (L := union (diff (union uc (union yes no)) yes)
      (diff (union uc (union yes no)) no)) (A := A) (ps := T)
    (dies := fun d => .conj (.disj (.lit (uc.contains d)) (.disj (Sa.fm d) (Sb.fm d)))
      (.disj (.neg (Sa.fm d)) (.neg (Sb.fm d))))
    (rest := Sa.keep != Sb.keep)
    (m := fun d => (uc.contains d || Sa.mem A d || Sb.mem A d) && (!Sa.mem A d || !Sb.mem A d))
    (fun d => by
      rw [contains_union, contains_diff, contains_diff, hlive, hy, hn]
      cases uc.contains d <;> cases Sa.mem A d <;> cases Sb.mem A d <;> rfl)
    (fun d _ => by simp only [LiveFm.eval_conj, LiveFm.eval_disj, LiveFm.eval_neg, LiveFm.eval_lit,
      mem, Bool.or_assoc])
    (fun d h => by
      simp only [T, contains_union, Bool.or_eq_false_iff] at h
      rw [mem_of_not_mem h.2.1, mem_of_not_mem h.2.2, h.1]
      cases Sa.keep <;> cases Sb.keep <;> cases A.contains d <;> rfl) q
  simp only
  rw [contains_union, hh, hlive, ifSum, rebase_mem, build_mem]
  cases hT : (union T sl.parts).contains q
  · simp only [T, contains_union, Bool.or_eq_false_iff] at hT
    rw [mem_of_not_mem hT.1.2.1, mem_of_not_mem hT.1.2.2, hT.1.1]
    simp only [heldFm, hT.2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, LiveFm.eval_lit,
      Bool.or_false, Bool.false_or]
    cases Sa.keep <;> cases Sb.keep <;> cases A.contains q <;> rfl
  · simp only [↓reduceIte, LiveFm.eval_disj, LiveFm.eval_lit, mem, Bool.or_assoc]
    rfl

/-- The summary of a loop whose test uses `uc` and whose body has the summary `Sb`: the slots
live before its second iteration, which starts with those the first leaves live, and the parts
of the slots that die on either edge of the loop. -/
def loopSum (sl : Slots) (uc : List Place) (Sb : LiveSum) : LiveSum :=
  let start := ofPlaces uc true
  let first := Sb.comp start
  let head := orSum start first
  let dies (d : Place) : LiveFm := .conj (head.fm d) (.disj (.neg (first.fm d)) (.neg (.atom (.mem d))))
  let start2 := rebase (build (union uc sl.parts)
    (fun s => .disj (start.fm s) (heldFm sl [] (union uc Sb.places) dies (!Sb.keep) s)) true)
  orSum start2 (Sb.comp start2)

/-- `loopSum` finds live the slots live before a loop, given a body whose summary is `Sb`. -/
theorem loopSum_mem (sl : Slots) (uc : List Place) (Sb : LiveSum) (body : List Place → List Place)
    (hb : ∀ X d, (body X).contains d = Sb.mem X d) (A : List Place) (q : Place) :
    (let start := union uc A
     let held := heldBy sl (union (diff (union start (body start)) (body start))
       (diff (union start (body start)) A)) []
     union (union start held) (body (union start held))).contains q = (loopSum sl uc Sb).mem A q := by
  let startS := ofPlaces uc true
  let firstS := Sb.comp startS
  have hs : ∀ d, (union uc A).contains d = startS.mem A d := fun d => by
    rw [contains_union, ofPlaces_mem, Bool.true_and]
  have hf : ∀ d, (body (union uc A)).contains d = firstS.mem A d := fun d => by
    rw [hb, comp_mem]; exact Sb.mem_congr (fun d => by rw [hs, contains_toList]) d
  have hh := heldBy_eval (sl := sl) (defined := []) (A := A) (ps := union uc Sb.places)
    (L := union (diff (union (union uc A) (body (union uc A))) (body (union uc A)))
      (diff (union (union uc A) (body (union uc A))) A))
    (dies := fun d => .conj ((orSum startS firstS).fm d) (.disj (.neg (firstS.fm d)) (.neg (.atom (.mem d)))))
    (rest := !Sb.keep)
    (m := fun d => (startS.mem A d || firstS.mem A d) && (!firstS.mem A d || !A.contains d))
    (fun d => by
      rw [contains_union, contains_diff, contains_diff, contains_union, hs, hf]
      cases startS.mem A d <;> cases firstS.mem A d <;> cases A.contains d <;> rfl)
    (fun d _ => by
      simp only [LiveFm.eval_conj, LiveFm.eval_disj, LiveFm.eval_neg, LiveFm.eval_atom,
        LiveAtom.eval_mem]
      rw [show ((orSum startS firstS).fm d).eval A = (orSum startS firstS).mem A d from rfl, orSum_mem]
      rfl)
    (fun d h => by
      simp only [contains_union, Bool.or_eq_false_iff] at h
      have h1 : startS.mem A d = A.contains d := by rw [ofPlaces_mem, h.1]; simp
      have h2 : firstS.mem A d = (Sb.keep && A.contains d) := by
        rw [comp_mem, mem_of_not_mem h.2, contains_toList, h1]
      rw [h1, h2]; cases Sb.keep <;> cases A.contains d <;> rfl)
  let start2S := rebase (build (union uc sl.parts) (fun s => .disj (startS.fm s)
    (heldFm sl [] (union uc Sb.places)
      (fun d => .conj ((orSum startS firstS).fm d) (.disj (.neg (firstS.fm d)) (.neg (.atom (.mem d)))))
      (!Sb.keep) s)) true)
  have h2 : ∀ d, (union (union uc A) (heldBy sl (union (diff (union (union uc A) (body (union uc A)))
      (body (union uc A))) (diff (union (union uc A) (body (union uc A))) A)) [])).contains d =
      start2S.mem A d := fun d => by
    rw [contains_union, hs, hh d, rebase_mem, build_mem]
    cases hd : (union uc sl.parts).contains d
    · simp only [contains_union, Bool.or_eq_false_iff] at hd
      simp only [ofPlaces_mem, hd, heldFm, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        LiveFm.eval_lit, Bool.or_false, Bool.true_and, Bool.false_or, startS]
    · simp only [↓reduceIte, LiveFm.eval_disj]; rfl
  show _ = (orSum start2S (Sb.comp start2S)).mem A q
  simp only
  rw [contains_union, h2, hb, orSum_mem, comp_mem]
  congr 1
  exact Sb.mem_congr (fun d => by rw [h2, contains_toList]) q

end LiveSum

end MojoGrimoire.Elab
