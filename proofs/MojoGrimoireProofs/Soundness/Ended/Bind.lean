import MojoGrimoireProofs.Soundness.Ended.Frame

/-!
How a call binds its parameters.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} {c : Nat}

theorem mem_cells {p : Name × Binding} : ∀ {env : Env}, p ∈ env → p.1 ≠ "$frame" → p.2.ref.loc ∈ cells env := by
  intro env hp hx
  unfold cells
  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using hx⟩, rfl⟩

/-- Two variables have two cells. -/
theorem Scope.apart {s S : Array Value} (sc : Scope s S h env) {x y : Name} {b b' : Binding} (ne : x ≠ y) (hx : x ≠ "$frame")
    (hy : y ≠ "$frame") (k : env.lookup x = some b) (k' : env.lookup y = some b') : b.ref.loc ≠ b'.ref.loc := by
  induction sc with
  | nil => cases k
  | mark m o sc ih =>
    rw [List.lookup_cons] at k k'
    have e : (x == "$frame") = false := by simpa using hx
    have e' : (y == "$frame") = false := by simpa using hy
    rw [e] at k; rw [e'] at k'
    exact ih k k'
  | @var h env z c m hz hp ha hl hs hn sc ih =>
    rw [List.lookup_cons] at k k'
    by_cases e : x = z
    · have e' : (y == z) = false := by simpa using fun h : y = z => ne (e.trans h.symm)
      rw [e'] at k'
      subst e
      simp only [beq_self_eq_true, Option.some.injEq] at k
      subst k
      intro same
      exact hn (same ▸ mem_cells (mem_of_lookup k') hy)
    · have e₁ : (x == z) = false := by simpa using e
      rw [e₁] at k
      by_cases e' : y = z
      · subst e'
        simp only [beq_self_eq_true, Option.some.injEq] at k'
        subst k'
        intro same
        exact hn (same ▸ mem_cells (mem_of_lookup k) hx)
      · have e₂ : (y == z) = false := by simpa using e'
        rw [e₂] at k'
        exact ih k k'

theorem discard_eq {α : Type} (x : EvalM α) : Functor.discard x = (x >>= fun _ => Pure.pure ()) := rfl

/-- What the parameters `ps` are bound to: `mut` ones to the cells of the variables `ms` of the caller,
others to new cells. -/
structure Bound (h : Held) (env : Env) (ps : List Param) (ms : List Name) (s S : St) (e : Env) (s' S' : St) : Prop where
  scope : Scope s'.store S'.store (ps.map fun prm => (prm.name, true)) e
  size : s.store.size ≤ s'.store.size
  left : ∀ l, l < s.store.size → s'.store[l]? = s.store[l]?
  right : ∀ l, l < S.store.size → S'.store[l]? = S.store[l]?
  cells : ∀ l ∈ Ended.cells e, l ∈ mutCells (ps.map (·.conv == .mutable)) e ∨ s.store.size ≤ l
  owned : ∀ l, Owned e l → s.store.size ≤ l
  muts : ∀ l ∈ mutCells (ps.map (·.conv == .mutable)) e, ∃ x ∈ ms, ∃ b, env.lookup x = some b ∧ x ≠ "$frame" ∧ b.ref.loc = l
  named : ∀ p ∈ e, p.1 ≠ "$frame"
  length : e.length = ps.length

theorem push_get {a : Array Value} {w : Value} : (∀ l, l < a.size → (a.push w)[l]? = a[l]?) ∧ (a.push w)[a.size]? = some w :=
  ⟨fun l lt => by rw [Array.getElem?_push]; simp [Nat.ne_of_lt lt], by simp⟩

theorem bindOk {n N : Nat} {ps : List Param} {ms : List Name} {as : List Arg} (given : Given env ps ms as) :
    (∀ prm ∈ ps, prm.name ≠ "$frame" ∧ prm.conv ≠ .out) → (∀ x ∈ ms, h.lookup x = some true) → ms.Nodup → Good s S →
    Scope s.store S.store h env → Sim t T 0 (bindParams q n ps as) (bindParams prog N ps as) s S
      fun e E s' S' => E = e ∧ Bound h env ps ms s S e s' S' := by
  induction given with
  | nil =>
    intro _ _ _ g _
    simp only [bindParams]
    exact .pure g ⟨rfl, .nil, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, by simp [Ended.cells], fun l ⟨_, h, _⟩ => (by cases h),
      by simp [mutCells], by simp, rfl⟩
  | @place prm ps ms as x b conv look path frame given ih =>
    intro names all nodup g₀ sc
    obtain ⟨name, out⟩ := names _ (.head _)
    have out : (prm.conv == .out) = false := by simpa using out
    have own : (prm.conv == .owned) = false := by rw [conv]; rfl
    have mt : (prm.conv == .mutable) = true := by rw [conv]; rfl
    simp only [bindParams, out, Bool.false_and, Bool.false_eq_true, ite_false]
    refine (ih (fun p hp => names p (.tail _ hp)) (fun x hx => all x (.tail _ hx)) (List.nodup_cons.mp nodup).2 g₀ sc).bind
      fun e E s' S' g ⟨eq, b'⟩ => ?_
    subst eq
    obtain ⟨b₀, look', -, -, mem, hc, -⟩ := sc.lookup (all x (.head _))
    rw [look] at look'; cases look'
    obtain ⟨v, f, a, a'⟩ := sc.same _ (hc rfl)
    have lt : b.ref.loc < s.store.size := sc.lt _ mem
    have cell : s'.store[b.ref.loc]? = some v := (b'.left _ lt).trans a
    have cell' : S'.store[b.ref.loc]? = some v := (b'.right _ (g₀.size ▸ lt)).trans a'
    refine Sim.apart (k' := 0) (b := (prm.name, ⟨b.ref, false, prm.ty, false, prm.conv⟩) :: E) (S' := S')
      (P := fun e s'' => e = (prm.name, ⟨b.ref, false, prm.ty, false, prm.conv⟩) :: E ∧ s'' = s')
      (Det.own (st := s'.store) ?_) ?_ (by omega) fun e st ⟨eq, eq'⟩ => ?_
    · simp only [own, discard_eq, bind_assoc, pure_bind]
      exact (detRead path cell f false).bind .pure
    · simp only [own, discard_eq, bind_assoc, pure_bind]
      exact (detRead path cell' f false).bind .pure
    · have eq' : st = s'.store := congrArg St.store eq'
      subst eq eq'
      have fresh : b.ref.loc ∉ cells E := fun h => by
        rcases b'.cells _ h with h | h
        · obtain ⟨y, hy, b₂, look₂, hy', e⟩ := b'.muts _ h
          exact sc.apart (fun e : x = y => (List.nodup_cons.mp nodup).1 (e ▸ hy)) frame hy' look look₂ e.symm
        · omega
      refine ⟨g, rfl, ?_⟩
      constructor
      · exact .var name path rfl (Nat.lt_of_lt_of_le lt b'.size) (fun _ => ⟨v, f, cell, cell'⟩) fresh b'.scope
      · exact b'.size
      · exact b'.left
      · exact b'.right
      · intro l hl
        rw [cells_cons name] at hl
        rw [List.map_cons, mutCells, mt]
        cases hl with
        | head => exact .inl (by simp)
        | tail _ hl => exact (b'.cells l hl).imp (fun h => List.mem_append_right _ h) id
      · rintro l ⟨p, hp, o, eq⟩
        cases hp with
        | head => cases o
        | tail _ hp => exact b'.owned l ⟨p, hp, o, eq⟩
      · intro l hl
        rw [List.map_cons, mutCells, mt] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact ⟨x, .head _, b, look, frame, (List.mem_singleton.mp hl).symm⟩
        · obtain ⟨y, hy, rest⟩ := b'.muts l hl
          exact ⟨y, .tail _ hy, rest⟩
      · intro p hp
        cases hp with
        | head => exact name
        | tail _ hp => exact b'.named p hp
      · simp [b'.length]
  | @value prm ps ms as w conv f given ih =>
    intro names all nodup g₀ sc
    obtain ⟨name, out⟩ := names _ (.head _)
    have out : (prm.conv == .out) = false := by simpa using out
    have mt : (prm.conv == .mutable) = false := by simpa using conv
    simp only [bindParams, out, Bool.false_and, Bool.false_eq_true, ite_false]
    refine (ih (fun p hp => names p (.tail _ hp)) all nodup g₀ sc).bind fun e E s' S' g ⟨eq, b'⟩ => ?_
    subst eq
    have new := push_get (a := s'.store) (w := w.narrow)
    have new' := push_get (a := S'.store) (w := w.narrow)
    refine Sim.apart (k' := 0) (b := (prm.name, ⟨⟨s'.store.size, []⟩, prm.conv == .owned, prm.ty, false, prm.conv⟩) :: E)
      (S' := { S' with store := S'.store.push w.narrow })
      (P := fun e s'' => e = (prm.name, ⟨⟨s'.store.size, []⟩, prm.conv == .owned, prm.ty, false, prm.conv⟩) :: E ∧
        s'' = { s' with store := s'.store.push w.narrow })
      (Det.own ?_) ?_ (by omega) fun e st ⟨eq, eq'⟩ => ?_
    · simp only [pure_bind]
      exact (detAlloc w.narrow).bind .pure
    · simp only [pure_bind]
      rw [g.size]
      exact (detAlloc w.narrow).bind .pure
    · have eq' : st = s'.store.push w.narrow := congrArg St.store eq'
      subst eq eq'
      have size : (s'.store.push w.narrow).size = s'.store.size + 1 := by simp
      have old := b'.size
      have old' : S.store.size ≤ S'.store.size := g₀.size ▸ g.size ▸ b'.size
      have good : Good { s' with store := s'.store.push w.narrow } { S' with store := S'.store.push w.narrow } := by
        refine ⟨g.output, g.system, by simp [g.size], fun l v hv => ?_, fun l v hv => ?_⟩
        · rw [Array.getElem?_push] at hv
          split at hv
          · cases hv; exact f.narrow.plain
          · exact g.left l v hv
        · rw [Array.getElem?_push] at hv
          split at hv
          · cases hv; exact f.narrow.plain
          · exact g.right l v hv
      refine ⟨good, rfl, ?_⟩
      constructor
      · refine .var name rfl rfl (by simp) (fun _ => ⟨_, f.narrow, new.2, by rw [g.size]; exact new'.2⟩)
          (fun h => absurd (b'.scope.lt _ h) (Nat.lt_irrefl _)) (b'.scope.keep (by simp) fun l hl => ?_)
        obtain ⟨v, f, a, a'⟩ := b'.scope.same l hl
        have lt := b'.scope.lt l (held_sub b'.scope l hl)
        exact ⟨v, f, (new.1 l lt).trans a, (new'.1 l (g.size ▸ lt)).trans a'⟩
      · simp only [size]; omega
      · intro l lt; exact (new.1 l (by omega)).trans (b'.left l lt)
      · intro l lt; exact (new'.1 l (by omega)).trans (b'.right l lt)
      · intro l hl
        rw [cells_cons name] at hl
        rw [List.map_cons, mutCells, mt]
        cases hl with
        | head => exact .inr old
        | tail _ hl => exact b'.cells l hl
      · rintro l ⟨p, hp, o, eq⟩
        cases hp with
        | head => subst eq; exact old
        | tail _ hp => exact b'.owned l ⟨p, hp, o, eq⟩
      · intro l hl
        rw [List.map_cons, mutCells, mt] at hl
        exact b'.muts l hl
      · intro p hp
        cases hp with
        | head => exact name
        | tail _ hp => exact b'.named p hp
      · simp [b'.length]

end MojoGrimoire.Soundness.Ended
