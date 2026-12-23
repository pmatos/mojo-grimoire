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

/- The two helpers below are not inlined: a list function specialized at the call site would
recompute, for each element, the list of places it is given. -/

/-- The places of `l` outside `P`. -/
@[noinline] def placesOutside (P l : List Place) : List Place := l.filter fun d => !P.contains d

/-- Each formula of `l` with its atoms replaced as `σ` says. -/
@[noinline] def substAll (σ : LiveAtom → LiveFm) (l : List (Place × LiveFm)) : List (Place × LiveFm) :=
  l.map fun (p, f) => (p, f.subst σ)

/-- The slots live before, given those live after: those of `places` whose formula holds, then
the others live after, when `keep` holds. -/
def toList (S : LiveSum) (after : List Place) : List Place :=
  S.places.filter (S.mem after) ++ (if S.keep then placesOutside S.places after else [])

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
  unfold toList placesOutside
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

/-- Whether `f` is the formula of a place `p` that a summary does not touch: `p` live after, when
`keep` holds, and false otherwise. -/
def plain (keep : Bool) (p : Place) : LiveFm → Bool
  | .lit b => !keep && !b
  | .test (.mem q) (.lit true) (.lit false) => keep && q == p
  | _ => false

/-- A plain formula holds as an untouched place is live. -/
theorem plain_eval {keep : Bool} {p : Place} {f : LiveFm} (h : plain keep p f = true) (A : List Place) :
    f.eval A = (keep && A.contains p) := by
  unfold plain at h
  split at h
  · cases keep <;> simp_all
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [LiveFm.eval, LiveFm.evalBy, LiveAtom.eval]
  · simp at h

/-- The places of `ps`, each once. -/
def nub : List Place → List Place
  | [] => []
  | p :: ps => if ps.contains p then nub ps else p :: nub ps

/-- `nub` keeps the places of a list. -/
theorem contains_nub (ps : List Place) (q : Place) : (nub ps).contains q = ps.contains q := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold nub
    rw [List.contains_cons]
    cases h : ps.contains p
    · simp only [Bool.false_eq_true, ↓reduceIte, List.contains_cons, ih]
    · simp only [↓reduceIte, ih]
      cases e : q == p
      · rfl
      · rw [beq_iff_eq.mp e, h]; rfl

/-- The summary of the places `ps`, each live as `f` says, and of the others, live after as
`keep` says. Each place is given once, and a place whose formula is plain is left out, so that
a summary touches only the places whose liveness it changes. -/
@[noinline] def build (ps : List Place) (f : Place → LiveFm) (keep : Bool) : LiveSum :=
  ⟨((nub ps).map fun p => (p, f p)).filter fun e => !plain keep e.1 e.2, keep⟩

/-- The formula that `build` gives each of its places. -/
theorem lookup_build (ps : List Place) (f : Place → LiveFm) (keep : Bool) (p : Place) :
    ((ps.map fun p => (p, f p)).filter fun e => !plain keep e.1 e.2).lookup p =
      if ps.contains p && !plain keep p (f p) then some (f p) else none := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, List.filter_cons, List.contains_cons]
    by_cases e : p = q
    · subst e
      cases hq : plain keep p (f p) <;> simp [hq, ih]
    · have : (p == q) = false := by simpa using e
      split <;> simp [List.lookup, this, ih]

/-- The places that `build` finds live. -/
theorem build_mem (ps : List Place) (f : Place → LiveFm) (keep : Bool) (A : List Place) (p : Place) :
    (build ps f keep).mem A p = if ps.contains p then (f p).eval A else (keep && A.contains p) := by
  unfold mem fm build
  rw [lookup_build, contains_nub]
  cases ps.contains p
  · cases keep <;> simp [LiveFm.eval, LiveAtom.eval]
  · cases hq : plain keep p (f p)
    · simp
    · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [plain_eval hq A]
      cases keep <;> simp [LiveFm.eval, LiveAtom.eval]

/-- That a live place outside `known` lies in the variable `x` at the path `path`. Only the places of
`known` that lie there count, so the fact names no others, and lists that differ elsewhere give the
same fact. -/
def otherAt (x : Name) (path : Path) (known : List Place) : LiveAtom :=
  .other x path (nub (known.filter fun d => splitPlace d == (x, path)))

/-- Leaving out the places that lie elsewhere keeps the fact. -/
theorem otherAt_eval (A : List Place) (x : Name) (path : Path) (known : List Place) :
    (otherAt x path known).eval A = (LiveAtom.other x path known).eval A := by
  simp only [otherAt, LiveAtom.eval, contains_nub]
  congr 1
  funext d
  by_cases h : splitPlace d = (x, path)
  · have : (known.filter fun d => splitPlace d == (x, path)).contains d = known.contains d := by
      apply Bool.eq_iff_iff.mpr
      simp [List.mem_filter, h]
    rw [this]
  · simp [h]

/-- A fact about the places outside `known`, restated over those outside `P` and the places of `P`
outside `known`. -/
def rebaseAtom (P : List Place) : LiveAtom → LiveFm
  | .mem p => .atom (.mem p)
  | .other x a t =>
    .disj (.atom (otherAt x a (if t.all P.contains then P else t ++ P)))
      (.any ((P.filter fun d => !t.contains d && splitPlace d == (x, a)).map fun d => .atom (.mem d)))

/-- Whether the formula states a fact about the places outside a list, which `rebaseAtom`
restates. -/
def _root_.MojoGrimoire.Elab.LiveFm.hasOther : LiveFm → Bool
  | .lit _ => false
  | .test (.mem _) yes no => yes.hasOther || no.hasOther
  | .test (.other ..) _ _ => true

/-- Restating a fact keeps its value. -/
theorem rebaseAtom_eval (P A : List Place) : ∀ a : LiveAtom, (rebaseAtom P a).eval A = a.eval A
  | .mem p => by simp [rebaseAtom, LiveFm.eval, LiveAtom.eval]
  | .other x a t => by
    apply Bool.eq_iff_iff.mpr
    simp only [rebaseAtom, LiveFm.eval, LiveFm.disj_evalBy, LiveFm.any_evalBy, LiveFm.atom_evalBy,
      List.any_map, Function.comp_def, otherAt_eval]
    simp only [LiveAtom.eval, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.mem_filter]
    split
    · next h =>
      simp only [List.all_eq_true, List.contains_iff_mem] at h
      simp only [Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at *
      grind
    · simp only [List.contains_append, Bool.eq_false_iff, ne_eq,
        List.contains_iff_mem] at *
      grind

/-- The same summary, with each atom that counts the places outside a list counting those outside
its own places: the atoms of its formulas stay few as summaries are combined. -/
def rebase (S : LiveSum) : LiveSum :=
  if S.touched.any (·.2.hasOther) then ⟨substAll (rebaseAtom S.places) S.touched, S.keep⟩ else S

/-- Rebasing keeps the touched places. -/
theorem rebase_places (S : LiveSum) : S.rebase.places = S.places := by
  unfold rebase
  split
  · simp [substAll, places, Function.comp_def]
  · rfl

/-- Rebasing keeps the places live. -/
theorem rebase_mem (S : LiveSum) (A : List Place) (p : Place) : S.rebase.mem A p = S.mem A p := by
  unfold rebase
  split
  · unfold mem fm
    simp only [substAll, lookup_map_snd]
    cases S.touched.lookup p
    · rfl
    · simp only [Option.map_some, LiveFm.eval, LiveFm.subst_evalBy]
      congr 1
      funext a
      exact rebaseAtom_eval _ _ a
  · rfl

/-- The formula, over `after`, of an atom about `G after`. -/
def atomThrough (G : LiveSum) : LiveAtom → LiveFm
  | .mem p => G.fm p
  | .other x a t =>
    let P := G.places
    .disj (.any ((P.filter fun d => !t.contains d && splitPlace d == (x, a)).map G.fm))
      (if G.keep then .atom (otherAt x a (t ++ P)) else .lit false)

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
    simp only [atomThrough, LiveFm.eval, LiveFm.disj_evalBy, LiveFm.any_evalBy, List.any_map,
      Function.comp_def]
    cases hk : G.keep
    · simp only [Bool.false_eq_true, ↓reduceIte, LiveFm.lit_evalBy, or_false, LiveAtom.eval,
        Bool.or_eq_true, List.any_eq_true, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true', hm]
      constructor
      · rintro ⟨d, ⟨hd, ht, hs⟩, hg⟩; exact ⟨d, hg, hs, ht⟩
      · rintro ⟨d, hg, hs, ht⟩
        by_cases hd : d ∈ G.places
        · exact ⟨d, ⟨hd, ht, hs⟩, hg⟩
        · have := (hout d hd).mp hg; rw [hk] at this; simp at this
    · simp only [↓reduceIte, LiveFm.atom_evalBy, otherAt_eval]
      simp only [LiveAtom.eval, Bool.or_eq_true, List.any_eq_true, List.mem_filter,
        Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', hm, List.contains_append,
        Bool.or_eq_false_iff]
      constructor
      · rintro (⟨d, ⟨hd, ht, hs⟩, hg⟩ | ⟨d, hdA, hs, ht, hp⟩)
        · exact ⟨d, hg, hs, ht⟩
        · refine ⟨d, (hout d (by simpa using hp)).mpr ⟨hk, hdA⟩, hs, ht⟩
      · rintro ⟨d, hg, hs, ht⟩
        by_cases hd : d ∈ G.places
        · exact Or.inl ⟨d, ⟨hd, ht, hs⟩, hg⟩
        · exact Or.inr ⟨d, ((hout d hd).mp hg).2, hs, ht, by simpa using hd⟩

/-- Whether both `S` and `G` find the place `p` live whatever is live after. -/
def always (S G : LiveSum) (p : Place) : Bool :=
  G.touched.lookup p matches some (.lit true) && S.touched.lookup p matches some (.lit true)

/-- The entries of `S` that say more than those of `G`, which follow them when `S` keeps the slots
live after it: a place read again and again is touched once. -/
@[noinline] def news (S G : LiveSum) : List (Place × LiveFm) :=
  if S.keep then S.touched.filter fun e => !always S G e.1 else S.touched

/-- `S` after `G`: the summary of `S (G after)`. A place that `S` does not touch keeps the
formula `G` gives it, when `S` keeps the slots live after it. The entries of `G` follow those of
`S` unchanged, those that `S` hides included, so that the list of `G` is shared, not copied. -/
def comp (S G : LiveSum) : LiveSum :=
  rebase ⟨substAll G.atomThrough (news S G) ++ (if S.keep then G.touched else []),
    S.keep && G.keep⟩

/-- A composed summary finds live what the first finds live before the slots the second finds. -/
theorem comp_mem (S G : LiveSum) (A : List Place) (p : Place) :
    (S.comp G).mem A p = S.mem (G.toList A) p := by
  rw [comp, rebase_mem]
  by_cases ha : S.keep = true ∧ always S G p = true
  · obtain ⟨hk, ha⟩ := ha
    have hn : (news S G).lookup p = none := by
      rw [news, ite_eq_left hk, lookup_filter (fun q => !always S G q), ha]; rfl
    unfold always at ha
    simp only [Bool.and_eq_true] at ha
    have hG : G.touched.lookup p = some (.lit true) := by revert ha; split <;> simp_all
    have hS : S.touched.lookup p = some (.lit true) := by
      have := ha.2; revert this; split <;> simp_all
    unfold mem fm substAll
    simp only
    rw [lookup_append_none (by rw [lookup_map_snd, hn]; rfl)]
    simp [hk, hG, hS]
  have hnews : (news S G).lookup p = S.touched.lookup p := by
    unfold news
    split
    · next hk =>
      have : always S G p = false := by simpa [hk] using ha
      rw [lookup_filter (fun q => !always S G q), this]; rfl
    · rfl
  unfold mem fm substAll
  cases hS : S.touched.lookup p with
  | some f =>
    simp only
    rw [lookup_append_some (f := f.subst G.atomThrough) (by rw [lookup_map_snd, hnews, hS]; rfl)]
    simp only [LiveFm.eval, LiveFm.subst_evalBy]
    congr 1
    funext a
    exact atomThrough_eval G A a
  | none =>
    simp only
    rw [lookup_append_none (by rw [lookup_map_snd, hnews, hS]; rfl)]
    cases hk : S.keep
    · simp [LiveFm.eval]
    · simp only [↓reduceIte, Bool.true_and]
      have h := contains_toList G A p
      unfold mem fm at h
      rw [LiveFm.eval_atom, LiveAtom.eval_mem, h]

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

/-- An open summary takes one summary for each destination. All of them
describe slots in terms of the same list, so an ordinary composition,
a branch and its held parts can use their usual formulas unchanged. -/
abbrev Inputs := LiveAtom.Target → LiveSum

/-- In the body of a loop, substitute the slots live after the loop for
`break`, and its head for `continue` and for the end of the body. Every
other way is that of the loop. -/
def atLoop (head : LiveSum) (i : Inputs) : Inputs
  | .next | .out (.exit .continueLoop) => head
  | .out (.exit .breakLoop) => i .next
  | t => i t

/-- A statement followed by a block continues with the block's summary
at its normal end only. -/
def before (tail : LiveSum) (i : Inputs) : Inputs
  | .next => tail
  | t => i t

/-- The summary that takes the places `ps` out of the slots live after. -/
def without (ps : List Place) : LiveSum := build ps (fun _ => .lit false) true

/-- `without` finds live what is live after, but the places it takes out. -/
theorem without_mem (ps A : List Place) (q : Place) :
    (without ps).mem A q = (A.contains q && !ps.contains q) := by
  rw [without, build_mem]; cases ps.contains q <;> simp

end LiveSum

end MojoGrimoire.Elab
