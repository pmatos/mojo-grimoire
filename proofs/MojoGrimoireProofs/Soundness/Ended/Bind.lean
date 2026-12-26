import MojoGrimoireProofs.Soundness.Ended.Frame
import MojoGrimoireProofs.Soundness.Ended.Temporaries
import MojoGrimoireProofs.Soundness.Ended.Registers

/-!
How a call binds its parameters.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog]

/-- Two variables have two cells. -/
theorem Scope.apart {s S : Array Value} (sc : Scope s S h env) {x y : Name} {b b' : Binding} (ne : x ≠ y) (hx : x ≠ "$frame")
    (hy : y ≠ "$frame") (own : Ended.lent b = false) (own' : Ended.lent b' = false) (k : env.lookup x = some b) (k' : env.lookup y = some b') : b.ref.loc ≠ b'.ref.loc := by
  induction sc with
  | nil => cases k
  | mark m o sc ih =>
    rw [List.lookup_cons] at k k'
    have e : (x == "$frame") = false := by simpa using hx
    have e' : (y == "$frame") = false := by simpa using hy
    rw [e] at k; rw [e'] at k'
    exact ih k k'
  | @var h env z c m hz hp ha ht hw hl hs hn sc ih =>
    rw [List.lookup_cons] at k k'
    by_cases e : x = z
    · have e' : (y == z) = false := by simpa using fun h : y = z => ne (e.trans h.symm)
      rw [e'] at k'
      subst e
      simp only [beq_self_eq_true, Option.some.injEq] at k
      subst k
      intro same
      exact hn (same ▸ mem_cells (mem_of_lookup k') hy own')
    · have e₁ : (x == z) = false := by simpa using e
      rw [e₁] at k
      by_cases e' : y = z
      · subst e'
        simp only [beq_self_eq_true, Option.some.injEq] at k'
        subst k'
        intro same
        exact hn (same ▸ mem_cells (mem_of_lookup k) hx own)
      · have e₂ : (y == z) = false := by simpa using e'
        rw [e₂] at k'
        exact ih k k'
  | @lent h env z c u m hz ha ho hb hc ht hv sc ih =>
    rw [List.lookup_cons] at k k'
    split at k
    · cases k; rw [hb] at own; cases own
    · split at k'
      · cases k'; rw [hb] at own'; cases own'
      · exact ih k k'

theorem scalar_lent {prm : Param} (k : scalarParam prm = true) {b : Binding} (ty : b.ty = prm.ty := by rfl) : lent b = false := by
  unfold lent
  split
  · rename_i e; rw [ty] at e; simp [scalarParam, e] at k
  · rfl

theorem scalar_noArray {prm : Param} (k : scalarParam prm = true) : NoArray prm.ty := by
  intro e n ty; simp [scalarParam, ty] at k

theorem discard_eq {α : Type} (x : EvalM α) : Functor.discard x = (x >>= fun _ => Pure.pure ()) := rfl

/-- What the parameters `ps` are bound to: `mut` ones to the cells of the variables `ms` of the caller, structs to
cells of its variables or to those from `k`, others to new cells. -/
structure Bound (g : Held) (env : Env) (k : Nat) (ps : List Param) (ms : List Name) (s S : St) (e : Env) (s' S' : St) : Prop where
  scope : Scope s'.store S'.store g e
  grown : Grown s.store s'.store
  grown' : Grown S.store S'.store
  left : ∀ l, l < s.store.size → s'.store[l]? = s.store[l]?
  right : ∀ l, l < S.store.size → S'.store[l]? = S.store[l]?
  cells : ∀ l ∈ Ended.cells e, l ∈ mutCells (ps.map (·.conv == .mutable)) e ∨ s.store.size ≤ l
  owned : ∀ l, Owned e l → s.store.size ≤ l
  muts : ∀ l ∈ mutCells (ps.map (·.conv == .mutable)) e, ∃ x ∈ ms, ∃ b, env.lookup x = some b ∧ x ≠ "$frame" ∧ b.ref.loc = l
  named : ∀ p ∈ e, p.1 ≠ "$frame"
  length : e.length = ps.length
  ins : ∀ p ∈ e, p.2.conv ≠ some .out
  lent : ∀ p ∈ e, Ended.lent p.2 = true → (∃ x b, env.lookup x = some b ∧ x ≠ "$frame" ∧ p.2.ref.loc = b.ref.loc) ∨ k ≤ p.2.ref.loc ∨ s.store.size ≤ p.2.ref.loc

theorem Bound.size {g : Held} {ps : List Param} {ms : List Name} {e : Env} {k : Nat} (b : Bound g env k ps ms s S e s' S') :
    s.store.size ≤ s'.store.size := b.grown.size

theorem push_get {a : Array Value} {w : Value} : (∀ l, l < a.size → (a.push w)[l]? = a[l]?) ∧ (a.push w)[a.size]? = some w :=
  ⟨fun l lt => by rw [Array.getElem?_push]; simp [Nat.ne_of_lt lt], by simp⟩

omit [NoCopies q] [NoCopies prog] in
theorem bindOk {n : Nat} {ps : List Param} {ms : List Name} {as : List Arg} {k : Nat} (given : Given q s.store S.store env k ps ms as) :
    ∀ {g₀ : Held}, Ended.params q ps = some g₀ → (∀ x ∈ ms, h.full x = some true) → ms.Nodup → Good s S →
    Scope s.store S.store h env → Sim t T (bindParams q n ps as) (fun N => bindParams prog N ps as) s S
      fun e E s' S' => E = e ∧ Bound g₀ env k ps ms s S e s' S' := by
  induction given with
  | nil =>
    intro g₀ known _ _ g _
    cases known
    simp only [bindParams]
    exact .pure g ⟨rfl, .nil, .refl, .refl, fun _ _ => rfl, fun _ _ => rfl, by simp [Ended.cells], fun l ⟨_, h, _⟩ => (by cases h),
      by simp [mutCells], by simp, rfl, by simp, by simp⟩
  | @struct k k' prm ps ms as a r p one l b given ih =>
    intro g₀ known all nodup start sc
    obtain ⟨c, g₁, name, one', rest, rfl⟩ := params_cons known
    rw [one] at one'
    cases one'
    obtain ⟨-, e⟩ | ⟨sn, _, ty, conv, -, -⟩ := param_cases one
    · cases e
    have mt : (prm.conv == .mutable) = false := by rw [conv]; rfl
    have out : (prm.conv == .out) = false := by rw [conv]; rfl
    have own : (prm.conv == .owned) = false := by rw [conv]; rfl
    have shown : shownWhole prm r = Pure.pure r := shownWhole_plain (by rw [ty]; exact nofun) r
    simp only [bindParams, out, Bool.false_and, Bool.false_eq_true, ite_false]
    refine (ih rest all nodup start sc).bind fun e E s' S' g ⟨eq, b'⟩ => ?_
    subst eq
    have l' := l.grown b'.grown b'.grown'
    have done : Bound ((prm.name, { full := false, parts := some p }) :: g₁) env k (prm :: ps) ms s S
        ((prm.name, ⟨r, false, prm.ty, false, prm.conv⟩) :: E) s' S' := by
      have is : lent ⟨r, false, prm.ty, false, prm.conv⟩ = true := by unfold lent; rw [ty]
      have noOut : some prm.conv ≠ some Conv.out := by rw [conv]; decide
      refine ⟨.lent name rfl rfl is ⟨rfl, rfl, by simpa using noOut⟩ rfl l' b'.scope, b'.grown, b'.grown', b'.left, b'.right, ?_, ?_, ?_, ?_,
        by simp [b'.length], List.forall_mem_cons.mpr ⟨noOut, b'.ins⟩, List.forall_mem_cons.mpr ⟨fun _ => ?_, fun p hp is => ?_⟩⟩
      · rw [cells_lent is, List.map_cons, mutCells, mt]; exact b'.cells
      · rintro l ⟨p, hp, o, eq⟩
        cases hp with
        | head => cases o
        | tail _ hp => exact b'.owned l ⟨p, hp, o, eq⟩
      · intro l hl
        rw [List.map_cons, mutCells, mt] at hl
        exact b'.muts l hl
      · intro p hp
        cases hp with
        | head => exact name
        | tail _ hp => exact b'.named p hp
      · cases b with
        | place look no e => exact .inl ⟨_, _, look, no, e⟩
        | temp _ le => exact .inr (.inl le)
      · refine (b'.lent p hp is).imp id fun h => ?_
        cases b with
        | place => exact h
        | temp _ le => omega
    cases b with
    | temp path le =>
      simp only [shown, ty, noteArray, Bool.false_eq_true, ite_false, pure_bind]
      rw [← ty]
      exact .pure g ⟨rfl, done⟩
    | place =>
      obtain ⟨v, w, a, a', -, part, fits⟩ := l'
      have whole := (param_whole one fits).facts.1
      refine Sim.apart (b := (prm.name, ⟨r, false, prm.ty, false, prm.conv⟩) :: E) (S' := S')
        (P := fun e s'' => e = (prm.name, ⟨r, false, prm.ty, false, prm.conv⟩) :: E ∧ s'' = s')
        (Sure.own (st := s'.store) ?_) (Sure.det ?_) fun e st ⟨eq, eq'⟩ => ?_
      · simp only [shown, own, discard_eq, bind_assoc, pure_bind]
        exact (Has.readWhole ⟨v, a, part⟩ whole false).bind .pure
      · simp only [shown, own, discard_eq, bind_assoc, pure_bind]
        exact (Has.readWhole ⟨v, a', part⟩ whole false).bind .pure
      · have eq' : st = s'.store := congrArg St.store eq'
        subst eq eq'
        exact ⟨g, rfl, done⟩
  | @place k prm ps ms as x b conv look path frame given ih =>
    intro g₀ known all nodup start sc
    obtain ⟨c, g₁, name, one, rest, rfl⟩ := params_cons known
    obtain ⟨scalar, rfl⟩ | ⟨_, _, -, conv', -⟩ := param_cases one
    rotate_left
    · rw [conv] at conv'; cases conv'
    have flat : lent ⟨b.ref, false, prm.ty, false, prm.conv⟩ = false := scalar_lent scalar
    have out : (prm.conv == .out) = false := by rw [conv]; rfl
    have own : (prm.conv == .owned) = false := by rw [conv]; rfl
    have mt : (prm.conv == .mutable) = true := by rw [conv]; rfl
    have shown : shownWhole prm b.ref = Pure.pure b.ref :=
      shownWhole_plain (by rcases (scalarParam_parts scalar).2 with h | h <;> rw [h] <;> exact nofun) _
    simp only [bindParams, out, Bool.false_and, Bool.false_eq_true, ite_false]
    refine (ih rest (fun x hx => all x (.tail _ hx)) (List.nodup_cons.mp nodup).2 start sc).bind
      fun e E s' S' g ⟨eq, b'⟩ => ?_
    subst eq
    obtain ⟨b₀, look', -, -, mem, hc, -⟩ := sc.lookup (all x (.head _))
    rw [look] at look'; cases look'
    obtain ⟨v, f, a, a'⟩ := sc.same _ (hc rfl)
    have lt : b.ref.loc < s.store.size := sc.lt _ mem
    have cell : s'.store[b.ref.loc]? = some v := (b'.left _ lt).trans a
    have cell' : S'.store[b.ref.loc]? = some v := (b'.right _ (start.size ▸ lt)).trans a'
    refine Sim.apart (b := (prm.name, ⟨b.ref, false, prm.ty, false, prm.conv⟩) :: E) (S' := S')
      (P := fun e s'' => e = (prm.name, ⟨b.ref, false, prm.ty, false, prm.conv⟩) :: E ∧ s'' = s')
      (Sure.own (st := s'.store) ?_) (Sure.det ?_) fun e st ⟨eq, eq'⟩ => ?_
    · simp only [shown, own, discard_eq, bind_assoc, pure_bind]
      exact (detRead path cell f.1 false).bind .pure
    · simp only [shown, own, discard_eq, bind_assoc, pure_bind]
      exact (detRead path cell' f.1 false).bind .pure
    · have eq' : st = s'.store := congrArg St.store eq'
      subst eq eq'
      have fresh : b.ref.loc ∉ cells E := fun h => by
        rcases b'.cells _ h with h | h
        · obtain ⟨y, hy, b₂, look₂, hy', e⟩ := b'.muts _ h
          exact sc.apart (fun e : x = y => (List.nodup_cons.mp nodup).1 (e ▸ hy)) frame hy' (sc.owns (all x (.head _)) look)
            (sc.owns (all y (.tail _ hy)) look₂) look look₂ e.symm
        · omega
      refine ⟨g, rfl, ?_⟩
      constructor
      · have other := f.1.plain.other
        exact .var name path rfl (fun h => by cases h) ⟨rfl, flat⟩ ⟨⟨v, cell, other⟩, v, cell', other⟩ (fun _ => ⟨v, f, cell, cell'⟩)
          fresh b'.scope
      · exact b'.grown
      · exact b'.grown'
      · exact b'.left
      · exact b'.right
      · intro l hl
        rw [cells_cons name flat] at hl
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
      · exact List.forall_mem_cons.mpr ⟨by simp [conv], b'.ins⟩
      · exact List.forall_mem_cons.mpr ⟨fun is => (by rw [flat] at is; cases is), b'.lent⟩
  | @value k prm ps ms as w conv f given ih =>
    intro g₀ known all nodup start sc
    have out : (prm.conv == .out) = false := by simpa using params_ins known _ (.head _)
    obtain ⟨c, g₁, name, one, rest, rfl⟩ := params_cons known
    obtain ⟨-, rfl⟩ | ⟨_, _, ty, -⟩ := param_cases one
    rotate_left
    · have := conv.2; simp [scalarParam, ty] at this
    have flat (r : Ref) : lent ⟨r, prm.conv == .owned, prm.ty, false, prm.conv⟩ = false := scalar_lent conv.2
    have mt : (prm.conv == .mutable) = false := by simpa using conv.1
    simp only [bindParams, out, Bool.false_and, Bool.false_eq_true, ite_false]
    refine (ih rest all nodup start sc).bind fun e E s' S' g ⟨eq, b'⟩ => ?_
    subst eq
    have new := push_get (a := s'.store) (w := w.narrow)
    have new' := push_get (a := S'.store) (w := w.narrow)
    have no := scalar_noArray conv.2
    simp only [pure_bind]
    refine Sim.sureLeft (detAllocAs _ no w.narrow) (Sim.bindRight (detAllocAs _ no w.narrow).det ?_)
    rw [← g.size]
    refine .pure (g.push (fun _ => f.narrow.plain) fun _ => f.narrow.plain).noted ?_
    · have size : (s'.store.push w.narrow).size = s'.store.size + 1 := by simp
      have old := b'.size
      have old' : S.store.size ≤ S'.store.size := start.size ▸ g.size ▸ b'.size
      refine ⟨rfl, ?_⟩
      constructor
      · refine .var name rfl rfl (fun h => by cases h) ⟨rfl, flat _⟩
          ⟨⟨_, new.2, f.narrow.plain.other⟩, _, by rw [g.size]; exact new'.2, f.narrow.plain.other⟩
          (fun _ => ⟨_, f.kept, new.2, by rw [g.size]; exact new'.2⟩)
          (fun h => absurd (b'.scope.lt _ h) (Nat.lt_irrefl _)) (b'.scope.keep .push .push fun l hl => ?_)
        obtain ⟨v, f, a, a'⟩ := b'.scope.same l hl
        have lt := b'.scope.lt l (held_sub b'.scope l hl)
        exact ⟨v, f, (new.1 l lt).trans a, (new'.1 l (g.size ▸ lt)).trans a'⟩
      · exact b'.grown.trans .push
      · exact b'.grown'.trans .push
      · intro l lt; exact (new.1 l (by omega)).trans (b'.left l lt)
      · intro l lt; exact (new'.1 l (by omega)).trans (b'.right l lt)
      · intro l hl
        rw [cells_cons name (flat _)] at hl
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
      · exact List.forall_mem_cons.mpr ⟨by simpa using out, b'.ins⟩
      · exact List.forall_mem_cons.mpr ⟨fun is => (by rw [flat] at is; cases is), b'.lent⟩
  | @copied k prm ps ms as w p one is fits given ih =>
    intro g₀ known all nodup start sc
    obtain ⟨c, g₁, name, one', rest, rfl⟩ := params_cons known
    rw [one] at one'
    cases one'
    obtain ⟨-, e⟩ | ⟨sn, _, ty, conv, -, -⟩ := param_cases one
    · cases e
    have mt : (prm.conv == .mutable) = false := by rw [conv]; rfl
    have out : (prm.conv == .out) = false := by rw [conv]; rfl
    have own : (prm.conv == .owned) = false := by rw [conv]; rfl
    simp only [bindParams, out, own, (param_whole one fits).facts.2.2, Bool.false_and, Bool.false_eq_true, ite_false]
    refine (ih rest all nodup start sc).bind fun e E s' S' g ⟨eq, b'⟩ => ?_
    subst eq
    have no : NoArray prm.ty := by rw [ty]; exact nofun
    have struct {x : Value} : isStruct w = false → Plain x := fun h => by rw [is] at h; cases h
    simp only [pure_bind]
    refine Sim.sureLeft (detAllocAs _ no w) (Sim.bindRight (detAllocAs _ no w).det ?_)
    rw [← g.size]
    have new := push_get (a := s'.store) (w := w)
    have new' := push_get (a := S'.store) (w := w)
    have old := b'.size
    have old' : S.store.size ≤ S'.store.size := start.size ▸ g.size ▸ b'.size
    have lends : lent ⟨⟨s'.store.size, []⟩, false, prm.ty, false, prm.conv⟩ = true := by unfold lent; rw [ty]
    have noOut : some prm.conv ≠ some Conv.out := by rw [conv]; decide
    have there : Lent (s'.store.push w) (S'.store.push w) p ⟨s'.store.size, []⟩ :=
      ⟨w, w, new.2, by rw [g.size]; exact new'.2, is, Value.get_nil, fits⟩
    refine .pure (g.push struct struct).noted ⟨rfl, .lent name rfl rfl lends ⟨rfl, rfl, by simpa using noOut⟩ rfl there
        (b'.scope.keep .push .push fun l hl => ?_), b'.grown.trans .push, b'.grown'.trans .push,
      fun l lt => (new.1 l (by omega)).trans (b'.left l lt), fun l lt => (new'.1 l (by omega)).trans (b'.right l lt), ?_, ?_, ?_,
      List.forall_mem_cons.mpr ⟨name, b'.named⟩, by simp [b'.length], List.forall_mem_cons.mpr ⟨noOut, b'.ins⟩,
      List.forall_mem_cons.mpr ⟨fun _ => .inr (.inr old), b'.lent⟩⟩
    · obtain ⟨v, f, a, a'⟩ := b'.scope.same l hl
      have lt := b'.scope.lt l (held_sub b'.scope l hl)
      exact ⟨v, f, (new.1 l lt).trans a, (new'.1 l (g.size ▸ lt)).trans a'⟩
    · rw [cells_lent lends, List.map_cons, mutCells, mt]; exact b'.cells
    · rintro l ⟨p, hp, o, eq⟩
      cases hp with
      | head => cases o
      | tail _ hp => exact b'.owned l ⟨p, hp, o, eq⟩
    · intro l hl
      rw [List.map_cons, mutCells, mt] at hl
      exact b'.muts l hl

end MojoGrimoire.Soundness.Ended
