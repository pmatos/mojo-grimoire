import MojoGrimoireProofs.Soundness.Ended.LateReads
import MojoGrimoireProofs.Soundness.Ended.Lending

/-!
Both runs read the operands of the fields of a new struct, which is then the same in both.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {prog : Program} [NoCopies prog]

/-- The operands of the fields of a new struct `c` with the parts `p`: one of a number or truth value may be read
late, and the value of a struct is there. -/
inductive Built (s S : Array Value) (h : Held) (env : Env) (c : Name) :
    Parts → List (Name × Ty) → List (Option Late) → List Operand → List Operand → Prop
  | nil : Built s S h env c (.done c) [] [] [] []
  | value {f : Name} {ty : Ty} {r : Parts} {fs : List (Name × Ty)} {l : Option Late} {ls : List (Option Late)} {o O : Operand}
      {os Os : List Operand} : ty = .int ∨ ty = .bool → Pair s S h env l o O → Built s S h env c r fs ls os Os →
      Built s S h env c (.field f (.leaf true) r) ((f, ty) :: fs) (l :: ls) (o :: os) (O :: Os)
  | struct {f : Name} {ty : Ty} {a r : Parts} {fs : List (Name × Ty)} {ls : List (Option Late)} {v : Value} {os Os : List Operand} :
      isStruct v = true → Fits a v → v.narrow = v → Built s S h env c r fs ls os Os →
      Built s S h env c (.field f a r) ((f, ty) :: fs) (none :: ls) (.val v :: os) (.val v :: Os)

theorem Built.move {s S s' S' : Array Value} {c : Name} {p : Parts} {fs : List (Name × Ty)} {ls : List (Option Late)} {os Os : List Operand}
    (b : Built s S h env c p fs ls os Os) (m : Moves h h' env s S s' S') : Built s' S' h' env c p fs ls os Os := by
  induction b with
  | nil => exact .nil
  | value ty p _ ih => exact .value ty (p.move m) ih
  | struct is fits n _ ih => exact .struct is fits n ih

/-- Reading in turn what has the second rank. -/
theorem Tri.loadTwo {α β σ : Type} {own : Bool} {rank : α → Nat} {xs : List α} {Step : σ → α → σ → Prop} {J : σ → St → Prop} {G : α → β → Prop}
    {load : Nat → α → EvalM β} {dl : Nat → α → β → EvalM Unit} {dp : Nat → α → EvalM Unit} {stage : Nat → α → EvalM (Option α)}
    {E : Machine → Prop} (each : ∀ x ∈ xs, ∀ i j s, Step i x j → J i s → Tri own t (fun N => load N x) s (fun y s' => G x y ∧ J j s') E)
    (two : ∀ x ∈ xs, rank x = 2) {i j : σ} (walk : Walk Step (fun _ => true) xs i j) (start : J i s) :
    Tri own t (fun N => Interp.loadOrRelease rank (load N) (dl N) (dp N) xs [] (stage N)) s (fun ys s' => Each G xs ys ∧ J j s') E := by
  have none : ∀ {xs : List α} {i : σ}, (∀ x ∈ xs, rank x = 2) → Walk (fun i x j => x ∈ xs ∧ Step i x j) (rank · == 1) xs i i := by
    intro xs i two
    suffices all : ∀ ys : List α, (∀ x ∈ ys, rank x = 2) → Walk (fun i x j => x ∈ xs ∧ Step i x j) (rank · == 1) ys i i from all xs two
    intro ys two
    induction ys with
    | nil => exact .nil
    | cons y ys ih => exact .skip (by simp [two y (.head _)]) (ih fun x hx => two x (.tail _ hx))
  have all : ∀ {ys : List α} {i j : σ}, (∀ y ∈ ys, y ∈ xs) → Walk Step (fun _ => true) ys i j →
      Walk (fun i x j => x ∈ xs ∧ Step i x j) (rank · == 2) ys i j := by
    intro ys i j sub w
    induction w with
    | nil => exact .nil
    | skip off _ _ => cases off
    | step _ st _ ih => exact .step (by simp [two _ (sub _ (.head _))]) ⟨sub _ (.head _), st⟩ (ih fun y hy => sub y (.tail _ hy))
  refine Tri.loadOrRelease (Step := fun i x j => x ∈ xs ∧ Step i x j) (fun x i j s st => each x st.1 i j s st.2) (fun x hx => .inr (two x hx))
    (fun x hx one => ?_) (none two) (all (fun _ h => h) walk) start
  rw [two x hx] at one; cases one

/-- What the operand `o` of a field gives. -/
def Got (S : Array Value) (o : Operand) (w : Value) : Prop := Gives S o w ∧ (o = .val w ∨ Flat w)

/-- What the explicit run does when it reads the operand of one field. -/
def FieldStep (s S : Array Value) (env : Env) (h : Held) (o : Operand) (h' : Held) : Prop :=
  (∃ v, o = .val v) ∧ h' = h ∨ ∃ l O g, Pair s S g env (some l) o O ∧ afterLoad (some l) h = some h'

theorem ownField {h₀ : Held} {s₀ : St} {o : Operand} (n : Nat) (st : FieldStep s₀.store S.store env h o h') (a : At S.store env h₀ s₀ h s) :
    Tri true t (fun _ => loadOperand prog n env o) s (fun w s' => Got S.store o w ∧ At S.store env h₀ s₀ h' s')
      (Stopped s₀ (Missing S.store o)) := by
  obtain ⟨f, st₀, rfl⟩ := a
  cases n with
  | zero => exact fun _ _ => .inl ⟨_, rfl⟩
  | succ n =>
    rcases st with ⟨⟨v, rfl⟩, rfl⟩ | ⟨l, O, g, p, k⟩
    · simp only [loadOperand]
      exact Tri.nested 1 (.pure ⟨⟨.inl rfl, .inl rfl⟩, f, _, rfl⟩)
    · refine ((triLoad (s := { s₀ with store := st₀ }) f.scope (p.grown f.grown) k (n + 1)).fails (E' := Stopped s₀ (Missing S.store o))
        fun m h => ⟨p.missing.mpr ⟨by simp, h.1⟩, h.2⟩).weaken ?_
      rintro w _ ⟨⟨r, f'⟩, st, rfl⟩
      exact ⟨⟨p.gives.2 r, .inr r.1⟩, f.trans f', _, rfl⟩

/-- What the other run finds of the operand of a field. -/
def Found (S : Array Value) (O : Operand) : Prop :=
  (∃ w, O = .val w) ∨ ∃ r, O = .loc r ∧ ((∃ w, Flat w ∧ Has S r w) ∨ Lacks S r)

theorem detField {O : Operand} (k : Found S.store O) :
    Tri false T (fun n => loadOperand prog n env O) S (fun w S' => Got S.store O w ∧ S' = S) (Stopped S (Missing S.store O)) := by
  rcases k with ⟨w, rfl⟩ | ⟨r, rfl, ⟨w, f, has⟩ | lacks⟩
  · refine Tri.succ ?_
    simp only [loadOperand]
    exact Tri.nested 1 (.pure ⟨⟨.inl rfl, .inl rfl⟩, rfl⟩)
  · exact (detLoad (O := .loc r) ⟨f, .inr ⟨r, rfl, has⟩⟩).tri.weaken fun _ _ ⟨e, e'⟩ => ⟨e ▸ ⟨.inr ⟨r, .inl rfl, has⟩, .inr f⟩, e'⟩
  · exact .inr (detMissing ⟨r, .inl rfl, lacks⟩ rfl lacks)

theorem Built.known {s₀ s S : Array Value} (sc : Scope s S h env) {c : Name} {p : Parts} {fs : List (Name × Ty)} {ls : List (Option Late)}
    {os Os : List Operand} (b : Built s₀ S h'' env c p fs ls os Os) (grown : Grown s₀ s) (ready : ∀ l, some l ∈ ls → Ready h l.name) :
    ∀ O ∈ Os, Found S O := by
  induction b with
  | nil => simp
  | struct _ _ _ _ ih => exact List.forall_mem_cons.mpr ⟨.inl ⟨_, rfl⟩, ih fun l m => ready l (.tail _ m)⟩
  | @value _ _ _ _ l _ _ _ _ _ _ p _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih fun l m => ready l (.tail _ m)⟩
    cases l with
    | none =>
      obtain ⟨w, f, -, r⟩ := p
      exact r.imp (fun e => ⟨w, e⟩) fun ⟨r, a, b, _⟩ => ⟨r, a, .inl ⟨w, f, b⟩⟩
    | some l =>
      have now := p.known sc grown fun l' e => by cases e; exact ready _ (.head _)
      obtain ⟨_, r, -, -, rfl, -⟩ := p
      refine .inr ⟨r, rfl, now.imp (fun ⟨w, f, g⟩ => ⟨w, f, ?_⟩) fun ⟨r', e, l⟩ => ?_⟩
      · rcases g with g | ⟨r', g | ⟨_, g⟩, has⟩ <;> cases g; exact has
      · rcases e with e | ⟨_, e⟩ <;> cases e; exact l

variable {κ : Type}

theorem Built.walk {F : Operand → Name × Ty → Operand × κ} (first : ∀ o f, (F o f).1 = o) {s S : Array Value} {c : Name} {p : Parts}
    {fs : List (Name × Ty)} {ls : List (Option Late)} {os Os : List Operand} (b : Built s S h'' env c p fs ls os Os) :
    ∀ {h h'}, loads ls h = some h' → Walk (fun i x j => FieldStep s S env i x.1 j) (fun _ => true) (os.zipWith F fs) h h' := by
  induction b with
  | nil => intro h h' k; cases k; exact .nil
  | struct _ _ _ _ ih => intro h h' k; exact .step rfl (.inl ⟨⟨_, first ..⟩, rfl⟩) (ih k)
  | @value _ _ _ _ l _ _ _ _ _ _ p _ ih =>
    intro h h' k
    rw [loads_cons, Option.bind_eq_some_iff] at k
    obtain ⟨g, k, k'⟩ := k
    refine .step rfl ?_ (ih k')
    rw [first]
    cases l with
    | none => cases k; obtain ⟨w, -, e, -⟩ := p; exact .inl ⟨⟨w, e⟩, rfl⟩
    | some l => exact .inr ⟨l, _, _, p, k⟩

theorem Built.ranks {F F' : Operand → Name × Ty → Operand × κ} {rank : Operand × κ → Nat}
    (two : ∀ (o : Operand) f, o.rank = 2 → (f.2 = .int ∨ f.2 = .bool ∨ ∃ v, o = .val v) → rank (F o f) = 2)
    (two' : ∀ (o : Operand) f, o.rank = 2 → (f.2 = .int ∨ f.2 = .bool ∨ ∃ v, o = .val v) → rank (F' o f) = 2) {s S : Array Value} {c : Name} {p : Parts}
    {fs : List (Name × Ty)} {ls : List (Option Late)} {os Os : List Operand} (b : Built s S h env c p fs ls os Os) :
    (∀ x ∈ os.zipWith F fs, rank x = 2) ∧ ∀ x ∈ Os.zipWith F' fs, rank x = 2 := by
  induction b with
  | nil => simp
  | struct _ _ _ _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨two _ _ rfl (.inr (.inr ⟨_, rfl⟩)), ih.1⟩, List.forall_mem_cons.mpr ⟨two' _ _ rfl (.inr (.inr ⟨_, rfl⟩)), ih.2⟩⟩
  | value ty p _ ih =>
    refine ⟨List.forall_mem_cons.mpr ⟨two _ _ p.ranks.1 ?_, ih.1⟩, List.forall_mem_cons.mpr ⟨two' _ _ p.ranks.2.1 ?_, ih.2⟩⟩ <;>
    · rcases ty with e | e
      · exact .inl e
      · exact .inr (.inl e)

/-- The new struct whose fields have the values `vs`. -/
def fieldwise (c : Name) (fs : List (Name × Ty)) (vs : List Value) : Value :=
  .struct c ((fs.zip vs).map fun ((x, _), v) => (x, v.narrow))

theorem Built.gives {F F' : Operand → Name × Ty → Operand × κ} (first : ∀ o f, (F o f).1 = o) (first' : ∀ o f, (F' o f).1 = o)
    {s S : Array Value} {c : Name} {p : Parts} {fs : List (Name × Ty)} {ls : List (Option Late)} {os Os : List Operand}
    (b : Built s S h env c p fs ls os Os) : ∀ {vs : List Value}, Each (fun x w => Got S x.1 w) (os.zipWith F fs) vs →
      Each (fun x w => Got S x.1 w) (Os.zipWith F' fs) vs ∧ Fits p (fieldwise c fs vs) := by
  induction b with
  | nil => intro vs e; cases e; exact ⟨.nil, rfl⟩
  | struct is fits n _ ih =>
    intro vs e
    cases e with | @cons _ w _ vs g e =>
    obtain ⟨rest, fr⟩ := ih e
    rw [first] at g
    have : w = _ := g.1.unique (.inl rfl)
    subst this
    refine ⟨.cons (by rw [first']; exact g) rest, _, _, _, rfl, ?_, fr⟩
    rw [n]; exact fits
  | @value _ _ _ _ l _ _ _ _ _ _ p _ ih =>
    intro vs e
    cases e with | @cons _ w _ vs g e =>
    obtain ⟨rest, fr⟩ := ih e
    rw [first] at g
    have flat : Flat w := by
      cases l with
      | none => obtain ⟨w', f, rfl, -⟩ := p; rwa [g.1.unique (.inl rfl)]
      | some l =>
        rcases g.2 with rfl | f
        · obtain ⟨_, _, -, -, -, e | ⟨e, -⟩⟩ := p <;> cases e
        · exact f
    refine ⟨.cons (by rw [first']; exact ⟨p.gives.1 g.1, .inr flat⟩) rest, _, _, _, rfl, ?_, fr⟩
    simp only [Fits, ite_true]
    exact flat.kept

theorem Built.lacks {F F' : Operand → Name × Ty → Operand × κ} (first : ∀ o f, (F o f).1 = o) (first' : ∀ o f, (F' o f).1 = o)
    {s S : Array Value} {c : Name} {p : Parts} {fs : List (Name × Ty)} {ls : List (Option Late)} {os Os : List Operand}
    (b : Built s S h env c p fs ls os Os) (m : ∃ x ∈ os.zipWith F fs, Missing S x.1) : ∃ x ∈ Os.zipWith F' fs, Missing S x.1 := by
  induction b with
  | nil => obtain ⟨x, hx, -⟩ := m; cases hx
  | struct _ _ _ _ ih =>
    obtain ⟨x, hx, m⟩ := m
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [first] at m; obtain ⟨_, e | ⟨_, e⟩, -⟩ := m <;> cases e
    · obtain ⟨y, hy, m⟩ := ih ⟨x, hx, m⟩; exact ⟨y, .tail _ hy, m⟩
  | value _ p _ ih =>
    obtain ⟨x, hx, m⟩ := m
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [first] at m; exact ⟨_, .head _, by rw [first']; exact (p.missing.mp m).2⟩
    · obtain ⟨y, hy, m⟩ := ih ⟨x, hx, m⟩; exact ⟨y, .tail _ hy, m⟩

/-- The explicit run reads the operands of the fields. -/
theorem ownFields {xs : List (Operand × κ)} (sc : Scope s.store S.store h env) {rank : Operand × κ → Nat} (two : ∀ x ∈ xs, rank x = 2)
    (walk : Walk (fun i x j => FieldStep s.store S.store env i x.1 j) (fun _ => true) xs h h') (n : Nat)
    {dl : Operand × κ → Value → EvalM Unit} {dp : Operand × κ → EvalM Unit} {stage : Operand × κ → EvalM (Option (Operand × κ))} :
    Tri true t (fun _ => Interp.loadOrRelease rank (fun x => loadOperand prog n env x.1) dl dp xs [] stage) s
      (fun vs s' => Each (fun x w => Got S.store x.1 w) xs vs ∧ At S.store env h s h' s') (Stopped s (∃ x ∈ xs, Missing S.store x.1)) :=
  Tri.loadTwo (own := true) (rank := rank) (load := fun _ x => loadOperand prog n env x.1) (dl := fun _ => dl) (dp := fun _ => dp)
    (stage := fun _ => stage) (G := fun x w => Got S.store x.1 w) (Step := fun i x j => FieldStep s.store S.store env i x.1 j)
    (J := At S.store env h s) (E := Stopped s (∃ x ∈ xs, Missing S.store x.1)) (fun x hx _ _ _ st j => (ownField n st j).fails fun _ h => ⟨⟨x, hx, h.1⟩, h.2⟩) two walk
    ⟨.refl sc, s.store, rfl⟩

/-- The other run reads the operands of the fields. -/
theorem detFields {xs : List (Operand × κ)} {rank : Operand × κ → Nat} (two : ∀ x ∈ xs, rank x = 2) (found : ∀ x ∈ xs, Found S.store x.1)
    {dl : Nat → Operand × κ → Value → EvalM Unit} {dp : Nat → Operand × κ → EvalM Unit} {stage : Nat → Operand × κ → EvalM (Option (Operand × κ))} :
    Tri false T (fun N => Interp.loadOrRelease rank (fun x => loadOperand prog N env x.1) (dl N) (dp N) xs [] (stage N)) S
      (fun vs S' => Each (fun x w => Got S.store x.1 w) xs vs ∧ S' = S) (Stopped S (∃ x ∈ xs, Missing S.store x.1)) := by
  have walk : ∀ xs : List (Operand × κ), Walk (fun (_ : Unit) (_ : Operand × κ) (_ : Unit) => True) (fun _ => true) xs () () := by
    intro xs
    induction xs with
    | nil => exact .nil
    | cons x _ ih => exact .step rfl trivial ih
  refine Tri.loadTwo (own := false) (rank := rank) (load := fun N x => loadOperand prog N env x.1) (dl := dl) (dp := dp) (stage := stage)
    (G := fun x w => Got S.store x.1 w) (Step := fun _ _ _ => True) (J := fun _ s' => s' = S) (E := Stopped S (∃ x ∈ xs, Missing S.store x.1)) ?_ two (walk _) rfl
  rintro x hx _ _ _ - rfl
  exact (detField (found x hx)).fails fun _ h => ⟨⟨x, hx, h.1⟩, h.2⟩

theorem got_all {xs : List (Operand × κ)} {S : Array Value} {vs : List Value} (e : Each (fun x w => Got S x.1 w) xs vs) (m : ∃ x ∈ xs, Missing S x.1) :
    False := by
  induction e with
  | nil => simp at m
  | cons y _ ih =>
    obtain ⟨x, hx, m⟩ := m
    rcases List.mem_cons.mp hx with rfl | hx
    · exact y.1.not m
    · exact ih ⟨x, hx, m⟩

theorem found_all {F : Operand → Name × Ty → Operand × κ} (first : ∀ o f, (F o f).1 = o) {S : Array Value} :
    ∀ {os : List Operand} {fs : List (Name × Ty)}, (∀ o ∈ os, Found S o) → ∀ x ∈ os.zipWith F fs, Found S x.1
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | o :: os, f :: fs, all =>
    List.forall_mem_cons.mpr ⟨by rw [first]; exact all _ (.head _), found_all first fun x hx => all x (.tail _ hx)⟩

/-- Both runs read the same fields, or fail. -/
theorem simFields {q q' : Program} [NoCopies q] [NoCopies q'] {F F' : Operand → Name × Ty → Operand × κ} (first : ∀ o f, (F o f).1 = o)
    (first' : ∀ o f, (F' o f).1 = o) {rank : Operand × κ → Nat}
    (two : ∀ (o : Operand) f, o.rank = 2 → (f.2 = .int ∨ f.2 = .bool ∨ ∃ v, o = .val v) → rank (F o f) = 2)
    (two' : ∀ (o : Operand) f, o.rank = 2 → (f.2 = .int ∨ f.2 = .bool ∨ ∃ v, o = .val v) → rank (F' o f) = 2) {c : Name} {p : Parts}
    {fs : List (Name × Ty)} {ls : List (Option Late)} {os Os : List Operand} (good : Good s S) (sc : Scope s.store S.store h env)
    (b : Built s.store S.store h env c p fs ls os Os) (k : loads ls h = some h') (n : Nat)
    {dl : Operand × κ → Value → EvalM Unit} {dl' : Nat → Operand × κ → Value → EvalM Unit}
    {dp : Operand × κ → EvalM Unit} {dp' : Nat → Operand × κ → EvalM Unit}
    {stage : Operand × κ → EvalM (Option (Operand × κ))} {stage' : Nat → Operand × κ → EvalM (Option (Operand × κ))} :
    Sim t T (Interp.loadOrRelease rank (fun x => loadOperand q n env x.1) dl dp (os.zipWith F fs) [] stage)
      (fun N => Interp.loadOrRelease rank (fun x => loadOperand q' N env x.1) (dl' N) (dp' N) (Os.zipWith F' fs) [] (stage' N)) s S fun vs Vs s' S' =>
      vs = Vs ∧ Fits p (fieldwise c fs vs) ∧ S' = S ∧ Fewer h h' env S.store s.store s'.store := by
  have ranks := b.ranks two two'
  have left := ownFields (t := t) (prog := q) (dl := dl) (dp := dp) (stage := stage) sc ranks.1 (b.walk first k) n
  have right := detFields (T := T) (prog := q') (env := env) (dl := dl') (dp := dp') (stage := stage') ranks.2
    (found_all first' (b.known sc .refl (loads_ready k).1))
  refine Sim.tri left right ?_ (fun _ _ _ a₁ b' => got_all (b.gives first first' a₁.1).1 b'.1) (fun _ _ _ a₁ b' => got_all a₁.1 (b.lacks first first' b'.1))
    fun m M a b => ⟨a.2.1.trans (good.output.trans b.2.1.symm), a.2.2.trans (good.system.trans b.2.2.symm)⟩
  rintro vs _ Vs S' ⟨e, f, st, rfl⟩ ⟨e', same⟩
  subst same
  obtain ⟨e'', fits⟩ := b.gives first first' e
  exact ⟨f.good good rfl rfl, Each.unique (fun _ _ _ _ x y => x.1.unique y.1) e'' e', fits, rfl, f⟩

end MojoGrimoire.Soundness.Ended
