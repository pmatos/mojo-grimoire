import MojoGrimoire.Elab.LiveFormula

/-!
Summaries of liveness. The slots live before a statement depend on those
live after it; a summary records that dependence once, as a formula for
each place the statement touches, so that the slots live before a block
follow from those after it without walking the block again. Summaries
compose: the summary of a block is that of its first statement after that
of the rest (`comp`). `MojoGrimoire.Elab.LiveSummaryStmt` gives the
summaries of single statements, and `MojoGrimoire.Elab.LiveTree` proves that
they find the slots that `liveStmt` and `liveBlock` find.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

/-- The members of a union are those of either list. -/
theorem contains_union (a b : List Place) (q : Place) :
    (union a b).contains q = (a.contains q || b.contains q) := by
  apply Bool.eq_iff_iff.mpr
  simp [union, List.mem_filter]
  grind

/-- The members of a difference are those of the first list outside the second. -/
theorem contains_diff (a b : List Place) (q : Place) :
    (diff a b).contains q = (a.contains q && !b.contains q) := by
  simp [diff]

/-- The parts that dying slots hold are the assigned parts below one of them, but those defined. -/
theorem contains_heldBy (sl : Slots) (dies defined : List Place) (q : Place) :
    (heldBy sl dies defined).contains q =
      (sl.parts.contains q && !defined.contains q && dies.any (belowPlace · q)) := by
  apply Bool.eq_iff_iff.mpr
  simp [heldBy, List.mem_filter, and_assoc]

/-- Lists with the same members agree on every `any`. -/
theorem any_congr_contains {a b : List Place} (h : ∀ d, a.contains d = b.contains d) (f : Place → Bool) :
    a.any f = b.any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  have h' : ∀ d, d ∈ a ↔ d ∈ b := fun d => by rw [← List.contains_iff_mem, h, List.contains_iff_mem]
  simp only [h']

/-- A fact holds of lists with the same members alike. -/
theorem LiveAtom.eval_congr {a b : List Place} (h : ∀ d, a.contains d = b.contains d) :
    ∀ x : LiveAtom, x.eval a = x.eval b
  | .mem p => h p
  | .other .. => any_congr_contains h _

/-- A formula takes one value over lists with the same members. -/
theorem LiveFm.eval_congr {a b : List Place} (h : ∀ d, a.contains d = b.contains d) (f : LiveFm) :
    f.eval a = f.eval b := by
  unfold LiveFm.eval
  rw [show (fun x : LiveAtom => x.eval a) = fun x => x.eval b from funext (LiveAtom.eval_congr h)]

/-- A summary of the slots live before a statement or a block, as a
function of those live after it: each place of `touched` is live when its
formula holds, and any other place is live when it is live after and
`keep` holds. -/
structure LiveSum where
  touched : List (Place × LiveFm)
  keep : Bool

namespace LiveSum

/-- The places the summary gives formulas for. -/
def places (S : LiveSum) : List Place := S.touched.map (·.1)

/-- The formula under which a place is live before. -/
def fm (S : LiveSum) (p : Place) : LiveFm :=
  match S.touched.lookup p with
  | some f => f
  | none => if S.keep then .atom (.mem p) else .lit false

/-- Whether the place is live before, given the slots live after. -/
def mem (S : LiveSum) (after : List Place) (p : Place) : Bool := (S.fm p).eval after

/-- The slots live before, given those live after: those of `places` whose formula holds, then
the others live after, when `keep` holds. -/
def toList (S : LiveSum) (after : List Place) : List Place :=
  S.places.filter (S.mem after) ++
    (if S.keep then after.filter fun d => !S.places.contains d else [])

/-- A place has no formula when it is not among the touched places. -/
theorem lookup_eq_none {l : List (Place × LiveFm)} {p : Place} :
    l.lookup p = none ↔ (l.map (·.1)).contains p = false := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    simp only [List.lookup, List.map_cons, List.contains_cons]
    by_cases e : p = k
    · subst e; simp
    · have : (p == k) = false := by simpa using e
      simp [this, ih]

/-- A place the summary does not touch is live before as it is after, when `keep` holds. -/
theorem fm_of_not_mem {S : LiveSum} {p : Place} (h : S.places.contains p = false) :
    S.fm p = if S.keep then .atom (.mem p) else .lit false := by
  unfold fm; rw [lookup_eq_none.mpr h]

/-- A place the summary does not touch is live before when it is live after and `keep` holds. -/
theorem mem_of_not_mem {S : LiveSum} {A : List Place} {p : Place} (h : S.places.contains p = false) :
    S.mem A p = (S.keep && A.contains p) := by
  unfold mem; rw [fm_of_not_mem h]
  cases S.keep <;> simp [LiveFm.eval, LiveAtom.eval]

/-- A summary finds the same places live before lists with the same members. -/
theorem mem_congr (S : LiveSum) {a b : List Place} (h : ∀ d, a.contains d = b.contains d) (p : Place) :
    S.mem a p = S.mem b p := LiveFm.eval_congr h _

/-- `toList` lists the places that the summary finds live. -/
theorem contains_toList (S : LiveSum) (A : List Place) (p : Place) :
    (S.toList A).contains p = S.mem A p := by
  unfold toList
  cases h : S.places.contains p
  · rw [mem_of_not_mem h]
    have : p ∉ S.places := by simpa using h
    cases S.keep <;> simp [List.mem_filter, this]
  · have : p ∈ S.places := List.contains_iff_mem.mp h
    cases S.keep <;> simp [List.mem_filter, this]

/-- The summary that keeps every slot. -/
def id : LiveSum := ⟨[], true⟩

/-- The summary that keeps every slot finds live those live after. -/
theorem id_mem (A : List Place) (p : Place) : id.mem A p = A.contains p := by
  rw [mem_of_not_mem (by rfl)]; rfl

/-- The summary of the places `ps`, each live as `f` says, and of the others, live after as
`keep` says. -/
def build (ps : List Place) (f : Place → LiveFm) (keep : Bool) : LiveSum := ⟨ps.map fun p => (p, f p), keep⟩

/-- The formula that `build` gives each of its places. -/
theorem lookup_build (ps : List Place) (f : Place → LiveFm) (p : Place) :
    (ps.map fun p => (p, f p)).lookup p = if ps.contains p then some (f p) else none := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, List.lookup, List.contains_cons]
    by_cases e : p = q
    · subst e; simp
    · have : (p == q) = false := by simpa using e
      simp [this, ih]

/-- The places that `build` finds live. -/
theorem build_mem (ps : List Place) (f : Place → LiveFm) (keep : Bool) (A : List Place) (p : Place) :
    (build ps f keep).mem A p = if ps.contains p then (f p).eval A else (keep && A.contains p) := by
  unfold mem fm build
  rw [lookup_build]
  cases ps.contains p <;> cases keep <;> simp [LiveFm.eval, LiveAtom.eval]

/-- A fact about the places outside `known`, restated over those outside `P` and the places of `P`
outside `known`. -/
def rebaseAtom (P : List Place) : LiveAtom → LiveFm
  | .mem p => .atom (.mem p)
  | .other x a t =>
    .disj (.atom (.other x a (if t.all P.contains then P else t ++ P)))
      (.any ((P.filter fun d => !t.contains d && splitPlace d == (x, a)).map fun d => .atom (.mem d)))

/-- Restating a fact keeps its value. -/
theorem rebaseAtom_eval (P A : List Place) : ∀ a : LiveAtom, (rebaseAtom P a).eval A = a.eval A
  | .mem p => by simp [rebaseAtom, LiveFm.eval, LiveAtom.eval]
  | .other x a t => by
    apply Bool.eq_iff_iff.mpr
    simp only [rebaseAtom, LiveFm.eval, LiveFm.disj_evalBy, LiveFm.any_evalBy, LiveFm.atom_evalBy,
      List.any_map, Function.comp_def, LiveAtom.eval, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.mem_filter]
    split
    · next h =>
      simp only [List.all_eq_true, List.contains_iff_mem] at h
      simp only [Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at *
      grind
    · simp only [List.contains_append, Bool.eq_false_iff, ne_eq,
        List.contains_iff_mem] at *
      grind

/-- The formula of a place in a list whose formulas are mapped. -/
theorem lookup_map_snd (g : LiveFm → LiveFm) (q : Place) :
    ∀ l : List (Place × LiveFm), (l.map fun (p, f) => (p, g f)).lookup q = (l.lookup q).map g
  | [] => rfl
  | (k, v) :: tl => by
    simp only [List.map_cons, List.lookup]
    cases q == k
    · exact lookup_map_snd g q tl
    · rfl

/-- The same summary, with each atom that counts the places outside a list counting those outside
its own places: the atoms of its formulas stay few as summaries are combined. -/
def rebase (S : LiveSum) : LiveSum :=
  ⟨S.touched.map fun (p, f) => (p, f.subst (rebaseAtom S.places)), S.keep⟩

/-- Rebasing keeps the touched places. -/
theorem rebase_places (S : LiveSum) : S.rebase.places = S.places := by
  simp [rebase, places, Function.comp_def]

/-- Rebasing keeps the places live. -/
theorem rebase_mem (S : LiveSum) (A : List Place) (p : Place) : S.rebase.mem A p = S.mem A p := by
  unfold mem fm
  simp only [rebase, lookup_map_snd]
  cases S.touched.lookup p
  · rfl
  · simp only [Option.map_some, LiveFm.eval, LiveFm.subst_evalBy]
    congr 1
    funext a
    exact rebaseAtom_eval _ _ a

/-- The formula, over `after`, of an atom about `G after`. -/
def atomThrough (G : LiveSum) : LiveAtom → LiveFm
  | .mem p => G.fm p
  | .other x a t =>
    .disj (.any ((G.places.filter fun d => !t.contains d && splitPlace d == (x, a)).map G.fm))
      (if G.keep then .atom (.other x a (t ++ G.places)) else .lit false)

/-- `atomThrough` gives the fact over the slots that `G` finds live. -/
theorem atomThrough_eval (G : LiveSum) (A : List Place) :
    ∀ a : LiveAtom, (G.atomThrough a).eval A = a.eval (G.toList A)
  | .mem p => by simp only [atomThrough, LiveAtom.eval, contains_toList]; rfl
  | .other x a t => by
    have hm : ∀ d, d ∈ G.toList A ↔ G.mem A d = true := fun d => by
      rw [← List.contains_iff_mem, contains_toList]
    have hout : ∀ d, d ∉ G.places → (G.mem A d = true ↔ G.keep = true ∧ d ∈ A) := fun d hd => by
      rw [mem_of_not_mem (by simpa using hd)]; simp
    apply Bool.eq_iff_iff.mpr
    simp only [atomThrough, LiveAtom.eval, LiveFm.eval, LiveFm.disj_evalBy, LiveFm.any_evalBy,
      List.any_map, Function.comp_def, Bool.or_eq_true, List.any_eq_true, List.mem_filter,
      Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', hm]
    cases hk : G.keep
    · simp only [Bool.false_eq_true, ↓reduceIte, LiveFm.lit_evalBy, or_false]
      constructor
      · rintro ⟨d, ⟨hd, ht, hs⟩, hg⟩; exact ⟨d, hg, hs, ht⟩
      · rintro ⟨d, hg, hs, ht⟩
        by_cases hd : d ∈ G.places
        · exact ⟨d, ⟨hd, ht, hs⟩, hg⟩
        · have := (hout d hd).mp hg; rw [hk] at this; simp at this
    · simp only [↓reduceIte, LiveFm.atom_evalBy, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, Bool.not_eq_true', List.contains_append, Bool.or_eq_false_iff]
      constructor
      · rintro (⟨d, ⟨hd, ht, hs⟩, hg⟩ | ⟨d, hdA, hs, ht, hp⟩)
        · exact ⟨d, hg, hs, ht⟩
        · refine ⟨d, (hout d (by simpa using hp)).mpr ⟨hk, hdA⟩, hs, ht⟩
      · rintro ⟨d, hg, hs, ht⟩
        by_cases hd : d ∈ G.places
        · exact Or.inl ⟨d, ⟨hd, ht, hs⟩, hg⟩
        · exact Or.inr ⟨d, ((hout d hd).mp hg).2, hs, ht, by simpa using hd⟩

/-- `S` after `G`: the summary of `S (G after)`. -/
def comp (S G : LiveSum) : LiveSum :=
  rebase (build (union S.places G.places) (fun p => (S.fm p).subst G.atomThrough) (S.keep && G.keep))

/-- A composed summary finds live what the first finds live before the slots the second finds. -/
theorem comp_mem (S G : LiveSum) (A : List Place) (p : Place) :
    (S.comp G).mem A p = S.mem (G.toList A) p := by
  rw [comp, rebase_mem, build_mem, contains_union]
  cases h : S.places.contains p || G.places.contains p
  · simp only [Bool.or_eq_false_iff] at h
    rw [mem_of_not_mem h.1, contains_toList, mem_of_not_mem h.2, Bool.and_assoc]
    rfl
  · simp only [↓reduceIte, LiveFm.eval, LiveFm.subst_evalBy]
    show (S.fm p).evalBy _ = (S.fm p).evalBy _
    congr 1
    funext a
    exact atomThrough_eval G A a

/-- Every place of `ps` live, and the others as `keep` says. -/
def ofPlaces (ps : List Place) (keep : Bool) : LiveSum := build ps (fun _ => .lit true) keep

/-- The places that `ofPlaces` finds live. -/
theorem ofPlaces_mem (ps : List Place) (keep : Bool) (A : List Place) (q : Place) :
    (ofPlaces ps keep).mem A q = (ps.contains q || (keep && A.contains q)) := by
  rw [ofPlaces, build_mem]; cases ps.contains q <;> rfl

/-- The places that either summary finds live. -/
def orSum (S G : LiveSum) : LiveSum :=
  rebase (build (union S.places G.places) (fun p => .disj (S.fm p) (G.fm p)) (S.keep || G.keep))

/-- `orSum` finds live what either summary does. -/
theorem orSum_mem (S G : LiveSum) (A : List Place) (q : Place) :
    (orSum S G).mem A q = (S.mem A q || G.mem A q) := by
  rw [orSum, rebase_mem, build_mem, contains_union]
  cases h : S.places.contains q || G.places.contains q
  · simp only [Bool.or_eq_false_iff] at h
    rw [mem_of_not_mem h.1, mem_of_not_mem h.2]
    cases S.keep <;> cases G.keep <;> simp
  · simp only [↓reduceIte, LiveFm.eval_disj, mem]

end LiveSum

end MojoGrimoire.Elab
