import MojoGrimoireProofs.Soundness.Ended.Frame
import MojoGrimoireProofs.Soundness.Ended.PartWrites

/-!
The memory of the two runs once an initializer has written to a field of the struct that it makes.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {s S a A : Array Value} {h : Held} {env : Env} {κ : Ctx} {x : Name} {b : Binding} {t : Parts} {v v' : Value}

/-- Stores that agree on the cells of the variables. -/
theorem Scope.rest (sc : Scope s S h env) (same : ∀ p ∈ env, p.1 ≠ "$frame" → a[p.2.ref.loc]? = s[p.2.ref.loc]? ∧ A[p.2.ref.loc]? = S[p.2.ref.loc]?) :
    Scope a A h env := by
  induction sc with
  | nil => exact .nil
  | mark b o _ ih => exact .mark b o (ih fun p hp => same p (.tail _ hp))
  | var hx hp ha ht hw hl hs hn _ ih =>
    obtain ⟨e, e'⟩ := same _ (.head _) hx
    exact .var hx hp ha ht hw ⟨by unfold Loose; rw [e]; exact hl.1, by unfold Loose; rw [e']; exact hl.2⟩
      (fun hc => by unfold Same; rw [e, e']; exact hs hc) hn (ih fun p hp => same p (.tail _ hp))
  | lent hx ha ho hb hc ht hv _ ih =>
    obtain ⟨e, e'⟩ := same _ (.head _) hx
    exact .lent hx ha ho hb hc ht (by unfold Lent; rw [e, e']; exact hv) (ih fun p hp => same p (.tail _ hp))

/-- The struct that an initializer makes is its parameter `out self`. -/
theorem Scope.self (sc : Scope s S h env) (parts : h.parts x = some t) (mine : h.mine x = true) :
    ∃ b, env.lookup x = some b ∧ b.conv = some .out ∧ x ≠ "$frame" := by
  induction sc with
  | nil => cases mine
  | @mark h env b _ sc ih =>
    obtain ⟨b', look, out, hx⟩ := ih parts mine
    exact ⟨b', by rw [List.lookup_cons, show (x == "$frame") = false by simpa using hx]; exact look, out, hx⟩
  | @var h env y c b hy hp ha ht hw hl hs hn sc ih =>
    rw [parts_cons] at parts
    rw [mine_cons] at mine
    rw [List.lookup_cons]
    by_cases e : (x == y) = true
    · simp [e, hw.1] at parts
    · simp only [e, Bool.false_eq_true, ite_false] at parts mine ⊢
      exact ih parts mine
  | @lent h env y c t b hy ha ho hb hc ht hv sc ih =>
    rw [parts_cons] at parts
    rw [mine_cons] at mine
    rw [List.lookup_cons]
    by_cases e : (x == y) = true
    · simp only [e, ite_true] at mine ⊢
      rw [hc.2.2] at mine
      exact ⟨b, rfl, beq_iff_eq.mp mine, by rw [beq_iff_eq.mp e]; exact hy⟩
    · simp only [e, Bool.false_eq_true, ite_false] at parts mine ⊢
      exact ih parts mine

/-- The scope once the struct that an initializer makes is another one, whose parts `k` gives. -/
theorem Scope.change (sc : Scope s S h env) (look : env.lookup x = some b) (hx : x ≠ "$frame") (out : b.conv = some .out) (path : b.ref.path = [])
    (parts : h.parts x = some t) (k : Parts → Parts)
    (once : env.Pairwise fun p p' => ¬ (p.2.conv = some .out ∧ p'.2.conv = some .out))
    (others : ∀ p ∈ env, p.1 ≠ "$frame" → Ended.lent p.2 = true → p.2.conv ≠ some .out → p.2.ref.loc ≠ b.ref.loc)
    (cell : s[b.ref.loc]? = some v) (was : isStruct v = true)
    (new : a[b.ref.loc]? = some v') (new' : A[b.ref.loc]? = some v') (is : isStruct v' = true) (fits : Fits (k t) v')
    (rest : ∀ l, l ≠ b.ref.loc → a[l]? = s[l]? ∧ A[l]? = S[l]?) : Scope a A (Ended.change x k h) env := by
  induction sc with
  | nil => cases look
  | @mark h env b' o sc ih =>
    rw [List.lookup_cons, show (x == "$frame") = false by simpa using hx] at look
    exact .mark b' o (ih look parts (List.pairwise_cons.mp once).2 fun p hp => others p (.tail _ hp))
  | @var h env y c b' hy hp ha ht hw hl hs hn sc ih =>
    rw [parts_cons] at parts
    rw [List.lookup_cons] at look
    by_cases e : (x == y) = true
    · simp [e, hw.1] at parts
    · simp only [e] at parts look
      simp only [Ended.change, e, Bool.false_eq_true, ite_false] at parts ⊢
      obtain ⟨e, e'⟩ := rest b'.ref.loc fun same => by
        obtain ⟨⟨w, c, no⟩, -⟩ := hl
        rw [same, cell] at c; cases c; rw [was] at no; cases no
      exact .var hy hp ha ht hw ⟨by unfold Loose; rw [e]; exact hl.1, by unfold Loose; rw [e']; exact hl.2⟩
        (fun hc => by unfold Same; rw [e, e']; exact hs hc) hn (ih look parts (List.pairwise_cons.mp once).2 fun p hp => others p (.tail _ hp))
  | @lent h env y c t' b' hy ha ho hb hc ht hv sc ih =>
    rw [parts_cons] at parts
    rw [List.lookup_cons] at look
    obtain ⟨first, once⟩ := List.pairwise_cons.mp once
    by_cases e : (x == y) = true
    · simp only [e, ite_true] at parts look
      simp only [Ended.change, e, ite_true]
      cases look
      rw [ht] at parts
      cases parts
      refine .lent hy ha ho hb hc (by rw [ht]; rfl) ⟨v', v', new, new', is, by rw [path]; rfl, fits⟩ (sc.rest fun p hp no => rest _ ?_)
      by_cases l : Ended.lent p.2 = true
      · exact others p (.tail _ hp) no l fun o => first p hp ⟨out, o⟩
      · intro same
        obtain ⟨⟨w, c, no⟩, -⟩ := sc.loose _ (mem_cells hp no (by simpa using l))
        rw [same, cell] at c; cases c; rw [was] at no; cases no
    · simp only [e] at parts look
      simp only [Ended.change, e, Bool.false_eq_true, ite_false] at parts ⊢
      obtain ⟨e, e'⟩ := rest _ (others _ (.head _) hy hb fun o => first _ (mem_of_lookup look) ⟨o, out⟩)
      exact .lent hy ha ho hb hc ht (by unfold Lent; rw [e, e']; exact hv) (ih look parts once fun p hp => others p (.tail _ hp))

/-- The memory once both runs have written the same value to a part of the struct that an initializer makes. -/
theorem written_left {s S : St} {p : Place} {w : Value} (f : Parts → Parts)
    (sc : Scope s.store S.store h env) (i : In κ env) (fr : Frame κ s.store S.store) (is : h.at p = some t) (mine : h.mine (root p) = true)
    (field : way p ≠ []) (fits : Fits (f t) w) (look : env.lookup (root p) = some b)
    (cell : s.store[b.ref.loc]? = some v) (cell' : S.store[b.ref.loc]? = some v) :
    ∃ v', v.set (steps p) w = some v' ∧ isStruct v' = true ∧ ∀ {k K : Array Value}, Both κ k K s.store S.store →
      Left κ (some (changeAt h p f)) env k K env env { s with store := s.store.set! b.ref.loc v' } { S with store := S.store.set! b.ref.loc v' } := by
  obtain ⟨⟨t₀, parts, at₀⟩, change, way, -⟩ := at_way is
  obtain ⟨b', look', out, hx⟩ := sc.self parts mine
  cases look'.symm.trans look
  obtain ⟨me, path⟩ := i.mine _ (mem_of_lookup look) out
  obtain ⟨b', look', -, -, ⟨v₀, w₀, c, -, was, part, fit₀⟩, -⟩ := sc.struct parts
  cases look'.symm.trans look
  rw [cell] at c; cases c
  rw [path] at part; cases part
  obtain ⟨v', set, fit₁, now⟩ := Fits.put fits fit₀ at₀
  have now := now field
  refine ⟨v', way ▸ set, now, fun le => ?_⟩
  have lt := (Array.getElem?_eq_some_iff.mp cell).1
  have lt' := (Array.getElem?_eq_some_iff.mp cell').1
  have got : (s.store.set! b.ref.loc v')[b.ref.loc]? = some v' := by rw [get_set]; simp [lt]
  have got' : (S.store.set! b.ref.loc v')[b.ref.loc]? = some v' := by rw [get_set]; simp [lt']
  have rest : ∀ l, l ≠ b.ref.loc → (s.store.set! b.ref.loc v')[l]? = s.store[l]? ∧ (S.store.set! b.ref.loc v')[l]? = S.store[l]? := fun l no =>
    ⟨by rw [get_set]; simp [no], by rw [get_set]; simp [no]⟩
  have but {x y : Array Value} (cx : x[b.ref.loc]? = some v) (cy : y[b.ref.loc]? = some v') (rest : ∀ l, l ≠ b.ref.loc → y[l]? = x[l]?) :
      GrownBut κ.me x y := fun l u e => by
    by_cases same : l = b.ref.loc
    · subst same; rw [cx] at e; cases e
      exact .inr (.inr ⟨me, was, v', cy, now⟩)
    · exact .inl ((rest l same).trans e)
  have g := but cell got fun l no => (rest l no).1
  have g' := but cell' got' fun l no => (rest l no).2
  refine ⟨_, rfl, rfl, ⟨[], rfl⟩, ?_, i, ?_, le.trans ⟨g, g'⟩⟩
  · rw [change]
    exact sc.change look hx out path parts _ i.once (fun p hp no l o same => i.others p hp no l o (by rw [me, same])) cell was got got' now fit₁ rest
  · have other {l : Nat} (no : κ.me ≠ some l) : l ≠ b.ref.loc := fun e => no (by rw [me, e])
    exact ⟨fr.grown.trans g, fr.grown'.trans g', fun l lt hl no => (rest l (other no)).1.trans (fr.left l lt hl no),
      fun l lt hl no => (rest l (other no)).2.trans (fr.right l lt hl no)⟩

end MojoGrimoire.Soundness.Ended
