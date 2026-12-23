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
  .any ((strictPrefixes (splitPlace q).2).map fun a => .atom (otherAt (splitPlace q).1 a known))

/-- `aboveOutside` holds when a place live after and outside `known` is strictly above `q`. -/
theorem aboveOutside_eval (q : Place) (known A : List Place) :
    (aboveOutside q known).eval A = A.any fun d => belowPlace d q && !known.contains d := by
  apply Bool.eq_iff_iff.mpr
  simp only [aboveOutside, LiveFm.eval, LiveFm.any_evalBy, List.any_map, Function.comp_def,
    LiveFm.atom_evalBy, otherAt_eval]
  simp only [LiveAtom.eval, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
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
def ifSumHeld (sl : Slots) (uc : List Place) (Sa Sb : LiveSum) : LiveSum :=
  let T := union uc (union Sa.places Sb.places)
  let live (d : Place) : LiveFm := .disj (.lit (uc.contains d)) (.disj (Sa.fm d) (Sb.fm d))
  let dies (d : Place) : LiveFm := .conj (live d) (.disj (.neg (Sa.fm d)) (.neg (Sb.fm d)))
  rebase (build (union T sl.parts) (fun s => .disj (live s) (heldFm sl [] T dies (Sa.keep != Sb.keep) s))
    (Sa.keep || Sb.keep))

/-- `ifSumHeld` finds live the slots live before an `if`. -/
theorem ifSumHeld_mem (sl : Slots) (uc : List Place) (Sa Sb : LiveSum) {A yes no : List Place}
    (hy : ∀ d, yes.contains d = Sa.mem A d) (hn : ∀ d, no.contains d = Sb.mem A d) (q : Place) :
    (let live := union uc (union yes no)
     union live (heldBy sl (union (diff live yes) (diff live no)) [])).contains q =
      (ifSumHeld sl uc Sa Sb).mem A q := by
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
  rw [contains_union, hh, hlive, ifSumHeld, rebase_mem, build_mem]
  cases hT : (union T sl.parts).contains q
  · simp only [T, contains_union, Bool.or_eq_false_iff] at hT
    rw [mem_of_not_mem hT.1.2.1, mem_of_not_mem hT.1.2.2, hT.1.1]
    simp only [heldFm, hT.2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, LiveFm.eval_lit,
      Bool.or_false, Bool.false_or]
    cases Sa.keep <;> cases Sb.keep <;> cases A.contains q <;> rfl
  · simp only [↓reduceIte, LiveFm.eval_disj, LiveFm.eval_lit, mem, Bool.or_assoc]
    rfl

/-- A summary adds a fixed set of slots to its input, leaving all others
unchanged. This includes the two loop destinations when the loop has no
assigned parts. -/
def addsOnly (S : LiveSum) : Bool :=
  S.keep && S.touched.all fun e => e.2 matches .lit true

theorem addsOnly_mem (S : LiveSum) (h : addsOnly S = true) (A : List Place) (q : Place) :
    S.mem A q = (S.places.contains q || A.contains q) := by
  simp only [addsOnly, Bool.and_eq_true, List.all_eq_true] at h
  cases hs : S.touched.lookup q with
  | none =>
    have hp : S.places.contains q = false := lookup_eq_none.mp hs
    rw [hp, mem_of_not_mem hp, h.1, Bool.true_and, Bool.false_or]
  | some f =>
    have hp : S.places.contains q = true := by
      cases e : S.places.contains q
      · rw [lookup_eq_none.mpr e] at hs; contradiction
      · rfl
    obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp hs
    have hu := h.2 (q, f) (by rw [eq]; simp)
    have ht : f = .lit true := by
      cases f with
      | lit b => cases b <;> first | rfl | contradiction
      | test => contradiction
    simp only [hp, mem, fm, hs, ht, LiveFm.eval_lit, Bool.true_or]

/-- Add the test and one branch's slots to the other. Share the longer
list so that a short exit before a long tail does not copy the tail. -/
def addBranch (uc : List Place) (S G : LiveSum) : LiveSum :=
  let fresh := (uc ++ S.places).filter fun d => (G.touched.lookup d).isNone
  (ofPlaces fresh true).comp G

/-- The extra slots are exactly those of the test and the other branch. -/
theorem addBranch_mem (uc : List Place) (S G : LiveSum) (hs : addsOnly S = true) (hg : addsOnly G = true)
    (A : List Place) (q : Place) :
    (addBranch uc S G).mem A q = (uc.contains q || (S.mem A q || G.mem A q)) := by
  simp only [addBranch, comp_mem, ofPlaces_mem, contains_toList, Bool.true_and,
    addsOnly_mem S hs, addsOnly_mem G hg]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_filter, List.mem_append,
    Option.isNone_iff_eq_none, lookup_eq_none, Bool.eq_false_iff, ne_eq]
  change ((q ∈ uc ∨ q ∈ S.places) ∧ q ∉ G.places ∨ q ∈ G.places ∨ q ∈ A) ↔ _
  grind

/-- Branches with no assigned parts that only add live slots can share
their continuation. Otherwise the general join includes any held parts. -/
def ifSum (sl : Slots) (uc : List Place) (Sa Sb : LiveSum) : LiveSum :=
  if sl.parts.isEmpty && Sa.addsOnly && Sb.addsOnly then
    if Sa.touched.length ≤ Sb.touched.length then addBranch uc Sa Sb else addBranch uc Sb Sa
  else ifSumHeld sl uc Sa Sb

/-- Both ways of joining the branches give all the live slots of the `if`. -/
theorem ifSum_mem (sl : Slots) (uc : List Place) (Sa Sb : LiveSum) {A yes no : List Place}
    (hy : ∀ d, yes.contains d = Sa.mem A d) (hn : ∀ d, no.contains d = Sb.mem A d) (q : Place) :
    (let live := union uc (union yes no)
     union live (heldBy sl (union (diff live yes) (diff live no)) [])).contains q =
      (ifSum sl uc Sa Sb).mem A q := by
  unfold ifSum
  split
  · next h =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    simp only [heldBy, h.1.1, List.filter_nil, contains_union, List.contains_nil, Bool.or_false, hy, hn]
    split
    · exact (addBranch_mem _ _ _ h.1.2 h.2 A q).symm
    · rw [addBranch_mem _ _ _ h.2 h.1.2, Bool.or_comm (Sb.mem A q)]
  · exact ifSumHeld_mem sl uc Sa Sb hy hn q

/-- The summary of a loop whose test uses `uc`, whose ways out go where `i`
says. The first pass finds the
slots that die on either edge. The second adds the parts that they hold
to the head. Each pass binds `continue` to its own head and `break` to
the slots live after the loop. With no assigned parts the two heads
are identical, so a single pass suffices. -/
def loopSum (sl : Slots) (uc : List Place) (B : Inputs → LiveSum) (i : Inputs) : LiveSum :=
  let after := i .next
  let start := (ofPlaces uc true).comp after
  let first := B (atLoop start i)
  if sl.parts.isEmpty then orSum start first else
  let dies (d : Place) : LiveFm :=
    .conj (.disj (start.fm d) (first.fm d)) (.disj (.neg (first.fm d)) (.neg (after.fm d)))
  let held := union uc (union first.places after.places)
  let start2 := rebase (build (union (union uc after.places) sl.parts)
    (fun s => .disj (start.fm s) (heldFm sl [] held dies (after.keep != first.keep) s)) after.keep)
  orSum start2 (B (atLoop start2 i))

/-- `loopSum` finds live the slots live before a loop, given a body summarized
by `B` and the slots `X` live after the loop. -/
theorem loopSum_mem (sl : Slots) (uc : List Place) (B : Inputs → LiveSum) (body : List Place → List Place)
    (A X : List Place) (i : Inputs) (hx : ∀ d, X.contains d = (i .next).mem A d)
    (hb : ∀ Y (S : LiveSum), (∀ d, Y.contains d = S.mem A d) →
      ∀ d, (body Y).contains d = (B (atLoop S i)).mem A d) (q : Place) :
    (let start := union uc X
     let held := heldBy sl (union (diff (union start (body start)) (body start))
       (diff (union start (body start)) X)) []
     union (union start held) (body (union start held))).contains q = (loopSum sl uc B i).mem A q := by
  let N := i .next
  let startS := (ofPlaces uc true).comp N
  let firstS := B (atLoop startS i)
  have hsm : ∀ d, startS.mem A d = (uc.contains d || N.mem A d) := fun d => by
    rw [comp_mem, ofPlaces_mem, Bool.true_and, contains_toList]
  have hs : ∀ d, (union uc X).contains d = startS.mem A d := fun d => by
    rw [contains_union, hsm, hx]
  have hf : ∀ d, (body (union uc X)).contains d = firstS.mem A d := hb _ startS hs
  rw [loopSum]
  by_cases hp : sl.parts.isEmpty = true
  · have empty := List.isEmpty_iff.mp hp
    simp only [hp, ↓reduceIte]
    simp only [heldBy, empty, List.filter_nil, union, List.append_nil]
    have close := orSum_mem startS firstS A q
    rw [← hs, ← hf, ← contains_union] at close
    exact close.symm
  simp only [hp]
  let diesS (d : Place) : LiveFm :=
    .conj (.disj (startS.fm d) (firstS.fm d)) (.disj (.neg (firstS.fm d)) (.neg (N.fm d)))
  have hh := heldBy_eval (sl := sl) (defined := []) (A := A)
    (ps := union uc (union firstS.places N.places))
    (L := union (diff (union (union uc X) (body (union uc X))) (body (union uc X)))
      (diff (union (union uc X) (body (union uc X))) X))
    (dies := diesS)
    (rest := N.keep != firstS.keep)
    (m := fun d => (startS.mem A d || firstS.mem A d) && (!firstS.mem A d || !N.mem A d))
    (fun d => by
      rw [contains_union, contains_diff, contains_diff, contains_union, hs, hf, hx]
      cases startS.mem A d <;> cases firstS.mem A d <;> cases (i .next).mem A d <;> rfl)
    (fun d _ => by
      simp only [diesS, LiveFm.eval_conj, LiveFm.eval_disj, LiveFm.eval_neg]
      rfl)
    (fun d h => by
      simp only [contains_union, Bool.or_eq_false_iff] at h
      have h1 : startS.mem A d = N.mem A d := by rw [hsm, h.1, Bool.false_or]
      have h2 : firstS.mem A d = (firstS.keep && A.contains d) := mem_of_not_mem h.2.1
      have h3 : N.mem A d = (N.keep && A.contains d) := mem_of_not_mem h.2.2
      rw [h1, h2, h3]; cases firstS.keep <;> cases N.keep <;> cases A.contains d <;> rfl)
  let start2S := rebase (build (union (union uc N.places) sl.parts) (fun s => .disj (startS.fm s)
    (heldFm sl [] (union uc (union firstS.places N.places)) diesS (N.keep != firstS.keep) s)) N.keep)
  have h2 : ∀ d, (union (union uc X) (heldBy sl (union (diff (union (union uc X) (body (union uc X)))
      (body (union uc X))) (diff (union (union uc X) (body (union uc X))) X)) [])).contains d =
      start2S.mem A d := fun d => by
    rw [contains_union, hs, hh d, rebase_mem, build_mem]
    cases hd : (union (union uc N.places) sl.parts).contains d
    · simp only [contains_union, Bool.or_eq_false_iff] at hd
      rw [hsm, hd.1.1, mem_of_not_mem hd.1.2]
      simp only [hd, heldFm, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        LiveFm.eval_lit, Bool.or_false, Bool.false_or]
    · simp only [↓reduceIte, LiveFm.eval_disj]; rfl
  show _ = (orSum start2S (B (atLoop start2S i))).mem A q
  rw [contains_union, h2, hb _ start2S h2, orSum_mem]

/-- The summary of a loop whose test uses `uc` and never fails: only a
`break` leaves it, so what follows the loop is live only where a `break` is. -/
def foreverSum (uc : List Place) (B : Inputs → LiveSum) (i : Inputs) : LiveSum :=
  orSum (ofPlaces uc false) (B (atLoop (ofPlaces uc false) i))

/-- `foreverSum` finds live the slots live before a loop whose test never fails. -/
theorem foreverSum_mem (uc : List Place) (B : Inputs → LiveSum) (body : List Place → List Place)
    (A : List Place) (i : Inputs)
    (hb : ∀ Y (S : LiveSum), (∀ d, Y.contains d = S.mem A d) →
      ∀ d, (body Y).contains d = (B (atLoop S i)).mem A d) (q : Place) :
    (union uc (body uc)).contains q = (foreverSum uc B i).mem A q := by
  have hs : ∀ d, uc.contains d = (ofPlaces uc false).mem A d := fun d => by
    rw [ofPlaces_mem, Bool.false_and, Bool.or_false]
  rw [foreverSum, orSum_mem, contains_union, hs, hb _ _ hs]

end LiveSum

end MojoGrimoire.Elab
