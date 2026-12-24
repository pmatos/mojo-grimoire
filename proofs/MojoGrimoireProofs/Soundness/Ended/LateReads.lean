import MojoGrimoireProofs.Soundness.Ended.Arguments

/-!
Both runs read the arguments of a call. An argument may be an element of a list
that a later argument made shorter: then both runs fail.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env}

theorem Args.gone {q : Program} {k : Nat} {s S : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args q s S h env k ps ls ms qs Qs) (g : ∃ q ∈ qs, Gone S q) : ∃ Q ∈ Qs, Gone S Q := by
  induction a with
  | nil => simp at g
  | struct _ _ b _ ih =>
    obtain ⟨q, hq, g⟩ := g
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨_, _, w, -⟩ := g; exact (w.noFixed b.fixed).elim
    · obtain ⟨Q, hQ, G⟩ := ih ⟨q, hq, g⟩; exact ⟨Q, .tail _ hQ, G⟩
  | place _ _ _ _ _ ih =>
    obtain ⟨q, hq, g⟩ := g
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨_, _, w, -⟩ := g; exact (w.noFixed (.inl ⟨_, rfl⟩)).elim
    · obtain ⟨Q, hQ, G⟩ := ih ⟨q, hq, g⟩; exact ⟨Q, .tail _ hQ, G⟩
  | value _ w w' p _ ih =>
    obtain ⟨q, hq, g⟩ := g
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨_, _, w₂, m⟩ := g
      cases w.unique w₂
      exact ⟨_, .head _, _, _, w', (p.missing.mp m).2⟩
    · obtain ⟨Q, hQ, G⟩ := ih ⟨q, hq, g⟩; exact ⟨Q, .tail _ hQ, G⟩

theorem set_true {x y : Name} : ∀ {h : Held}, (Ended.set y false h).full x = some true → h.full x = some true
  | [], e => by simp [Ended.set] at e; cases e
  | (z, d) :: h, e => by
    simp only [Ended.set] at e
    split at e
    · rw [full_cons] at e ⊢
      split at e
      · split at e <;> cases e
      · rename_i no; rw [ite_eq_right no]; exact e
    · rw [full_cons] at e ⊢
      split at e
      · rename_i yes; rw [ite_eq_left yes]; exact e
      · rename_i no; rw [ite_eq_right no]; exact set_true e

theorem drops_true {x : Name} : ∀ {ps : List Place} {h g : Held}, drops ps h = some g → g.full x = some true →
    h.full x = some true
  | [], h, g, k, e => by cases k; exact e
  | p :: ps, h, g, k, e => by
    simp only [drops, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨h₁, k, k'⟩ := k
    have e := drops_true k' e
    cases p with
    | var y =>
      simp only [Ended.drop, Option.map_eq_some_iff] at k
      obtain ⟨h₂, k, rfl⟩ := k
      obtain ⟨rfl, -⟩ := read_some k
      exact set_true e
    | _ => simp [Ended.drop] at k

theorem set_parts {x y : Name} {c : Bool} : ∀ {h : Held}, (Ended.set y c h).parts x = h.parts x
  | [] => rfl
  | (z, d) :: h => by
    simp only [Ended.set]
    split <;> rw [parts_cons, parts_cons]
    rw [set_parts]

theorem drops_parts {x : Name} : ∀ {ps : List Place} {h g : Held}, drops ps h = some g → g.parts x = h.parts x
  | [], h, g, k => by cases k; rfl
  | p :: ps, h, g, k => by
    simp only [drops, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨h₁, k, k'⟩ := k
    rw [drops_parts k']
    cases p with
    | var y =>
      simp only [Ended.drop, Option.map_eq_some_iff] at k
      obtain ⟨h₂, k, rfl⟩ := k
      obtain ⟨rfl, -⟩ := read_some k
      exact set_parts
    | _ => simp [Ended.drop] at k

theorem afterLoad_true {l : Option Late} {h g : Held} (k : afterLoad l h = some g) {x : Name} (e : g.full x = some true) :
    h.full x = some true := by
  cases l with
  | none => cases k; exact e
  | some l =>
    simp only [afterLoad, Late.load, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨_, k, k'⟩ := k
    obtain ⟨rfl, -⟩ := reads_some k
    exact drops_true k' e

theorem afterLoad_parts {l : Option Late} {h g : Held} (k : afterLoad l h = some g) {x : Name} : g.parts x = h.parts x := by
  cases l with
  | none => cases k; rfl
  | some l =>
    simp only [afterLoad, Late.load, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨_, k, k'⟩ := k
    obtain ⟨rfl, -⟩ := reads_some k
    exact drops_parts k'

/-- What is read late may be read before, and what may be read after late reads. -/
theorem loads_ready : ∀ {ls : List (Option Late)} {h h' : Held}, loads ls h = some h' →
    (∀ l, some l ∈ ls → Ready h l.name) ∧ ∀ x, Ready h' x → Ready h x
  | [], h, h', k => by cases k; exact ⟨by simp, fun _ e => e⟩
  | l :: ls, h, h', k => by
    rw [loads_cons, Option.bind_eq_some_iff] at k
    obtain ⟨g, k, k'⟩ := k
    obtain ⟨now, back⟩ := loads_ready k'
    have one {x : Name} : Ready g x → Ready h x := Or.imp (afterLoad_true k) (by rw [afterLoad_parts k]; exact id)
    refine ⟨fun m hm => ?_, fun x e => one (back x e)⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [afterLoad, Late.load, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
      obtain ⟨_, k, -⟩ := k
      exact (reads_some k).2
    · exact one (now m hm)

/-- What the other run finds of an operand that is read late. -/
theorem Pair.known {s₀ s S : Array Value} (sc : Scope s S h env) {l : Option Late} {o O : Operand} (p : Pair s₀ S h'' env l o O)
    (grown : Grown s₀ s) (k : ∀ l', l = some l' → Ready h l'.name) : (∃ w, Flat w ∧ Gives S O w) ∨ Missing S O := by
  cases l with
  | none =>
    obtain ⟨w, f, -, r⟩ := p
    exact .inl ⟨w, f, r.imp id fun ⟨r, a, b, _⟩ => ⟨r, .inl a, b⟩⟩
  | some l =>
    obtain ⟨b, r, look, leads, rfl, -⟩ := p
    exact ((leads.grown grown .refl).cases sc look (k l rfl)).2.imp (fun ⟨w, a, b⟩ => ⟨w, b, .inr ⟨r, .inl rfl, a⟩⟩) fun a => ⟨r, .inl rfl, a⟩

theorem Args.known {q : Program} {k : Nat} {s S : Array Value} (sc : Scope s S h env) {ps : List Param} {ls : List (Bool × Option Late)}
    {ms : List Name} {qs Qs : List Pending} (a : Args q s S h'' env k ps ls ms qs Qs) (ready : ∀ own l, (own, some l) ∈ ls → Ready h l.name) :
    ∀ Q ∈ Qs, (∃ a, Yields S Q a) ∨ Gone S Q := by
  induction a with
  | nil => simp
  | struct _ _ b _ ih =>
    exact List.forall_mem_cons.mpr ⟨.inl ⟨_, .inl ⟨rfl, b.fixed⟩⟩, ih fun own l m => ready own l (.tail _ m)⟩
  | place _ _ _ _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨.inl ⟨_, .inl ⟨rfl, .inl ⟨_, rfl⟩⟩⟩, ih fun own l m => ready own l (.tail _ m)⟩
  | value _ _ w p _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih fun own l m => ready own l (.tail _ m)⟩
    exact (p.known sc .refl fun l e => ready _ l (by rw [← e]; exact .head _)).imp (fun ⟨v, f, g⟩ => ⟨_, .inr ⟨_, _, v, w, rfl, f, g⟩⟩) fun m => ⟨_, _, w, m⟩

/-- Both runs read the same arguments, or fail. -/
theorem simArgs {q q' p : Program} {c : Nat} [NoCopies q] [NoCopies q'] {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (good : Good s S)
    (sc : Scope s.store S.store h env) (a : Args p s.store S.store h env c ps ls ms qs Qs) (k : loads (ownLate ls) h = some h')
    (k' : loads (otherLate ls) h' = some h'') (n : Nat) :
    Sim t T (loadArgs q n env qs) (fun N => loadArgs q' N env Qs) s S fun as As s' S' =>
      as = As ∧ Given p s'.store S'.store env c ps ms as ∧ (Each (Yields S.store) qs as ∧ Each (Yields S.store) Qs as) ∧ S' = S ∧
        Fewer h h'' env S.store s.store s'.store := by
  have known := a.known sc fun own l m => by
    cases own with
    | true => exact (loads_ready k).1 l (List.mem_map.mpr ⟨_, m, rfl⟩)
    | false => exact (loads_ready k).2 _ ((loads_ready k').1 l (List.mem_map.mpr ⟨_, m, rfl⟩))
  have left : Tri true t (fun _ => loadArgs q n env qs) s (fun as s' => Each (Yields S.store) qs as ∧ At S.store env h s h'' s')
      (Stopped s (∃ q ∈ qs, Gone S.store q)) := by
    cases n with
    | zero => exact fun _ _ => .inl ⟨_, rfl⟩
    | succ n =>
      unfold loadArgs
      refine Tri.nested (x := fun _ => loadPending (loadArg q n env) (destroy q n) qs [] (loadGetter q n env)) 1 ?_
      exact Tri.loadPending (load := fun _ => loadArg q n env) (destroy := fun _ => destroy q n) (call := fun _ => loadGetter q n env)
        (J := At S.store env h s) (fun q hq _ _ _ st j => (ownArg n st j).fails
        fun _ h => ⟨⟨q, hq, h.1⟩, h.2⟩) a.ranks.1 (a.walkOwn k) (a.walkOther k') ⟨.refl sc, s.store, rfl⟩
  have right : Tri false T (fun N => loadArgs q' N env Qs) S (fun as S' => Each (Yields S.store) Qs as ∧ S' = S)
        (Stopped S (∃ Q ∈ Qs, Gone S.store Q)) := by
    refine Tri.succ ?_
    unfold loadArgs
    refine Tri.nested 1 ?_
    have walk (r : Nat) : ∀ Qs : List Pending, Walk (fun (_ : Unit) (_ : Pending) (_ : Unit) => True) (Pending.rank · == r) Qs () () := by
      intro Qs
      induction Qs with
      | nil => exact .nil
      | cons Q _ ih =>
        cases on : Q.rank == r
        · exact .skip on ih
        · exact .step on trivial ih
    refine Tri.loadPending (load := fun N => loadArg q' N env) (J := fun _ s' => s' = S) (G := Yields S.store) ?_ a.ranks.2 (walk 1 _) (walk 2 _) rfl
    rintro Q hQ _ _ _ - rfl
    exact (detArg (known Q hQ) (a.notLast Q hQ)).fails fun _ h => ⟨⟨Q, hQ, h.1⟩, h.2⟩
  have clash {xs : List Pending} {as : List Arg} (e : Each (Yields S.store) xs as) (g : ∃ q ∈ xs, Gone S.store q) : False := by
    induction e with
    | nil => simp at g
    | cons y _ ih =>
      obtain ⟨q, hq, g⟩ := g
      rcases List.mem_cons.mp hq with rfl | hq
      · exact y.not g
      · exact ih ⟨q, hq, g⟩
  refine Sim.tri left right ?_ (fun _ _ _ a₁ b => clash (a.given a₁.1).2 b.1) (fun _ _ _ a₁ b => clash a₁.1 (a.gone b.1))
    fun m M a b => ⟨a.2.1.trans (good.output.trans b.2.1.symm), a.2.2.trans (good.system.trans b.2.2.symm)⟩
  rintro as _ As S' ⟨e, f, st, rfl⟩ ⟨e', same⟩
  subst same
  obtain ⟨g, e''⟩ := a.given e
  exact ⟨f.good good rfl rfl, Each.unique (G := Yields S'.store) (fun _ _ _ _ x y => x.unique y) e'' e', g.grown f.grown .refl, ⟨e, e''⟩, rfl, f⟩

end MojoGrimoire.Soundness.Ended
