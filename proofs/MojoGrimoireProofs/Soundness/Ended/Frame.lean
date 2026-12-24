import MojoGrimoireProofs.Soundness.Ended.Unwind

/-!
What a call may change of its callers: the cells of its `mut` arguments
(`Frame`). `BlockOk` says what the proof shows of a block.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog]
  {α β : Type}

/-- The cells of the `mut` parameters, which `muts` tells, of a function whose parameters are `bound`. -/
def mutCells : List Bool → Env → List Nat
  | m :: ms, (_, b) :: bound => (if m then [b.ref.loc] else []) ++ mutCells ms bound
  | _, _ => []

/-- The cell of the struct that an initializer makes, its first parameter: none in a function that is no initializer. -/
def selfCell (x : Exit) (bound : Env) : Option Nat := x.made.bind fun _ => bound.head?.map (·.2.ref.loc)

/-- A call under way: the stores of the two runs when it began, what must hold where it ends, and its parameters. -/
structure Ctx where
  left : Array Value
  right : Array Value
  exit : Exit
  mark : Binding
  bound : Env
  named : ∀ p ∈ bound, p.1 ≠ "$frame"
  length : bound.length = exit.muts.length
  small : ∀ l ∈ mutCells exit.muts bound, l < left.size
  size : left.size = right.size
  old : ∀ l, selfCell exit bound = some l → l < left.size

variable {κ : Ctx}

def Ctx.cells (κ : Ctx) : List Nat := mutCells κ.exit.muts κ.bound

/-- The cell of the struct that the call makes. -/
def Ctx.me (κ : Ctx) : Option Nat := selfCell κ.exit κ.bound

/-- A call changes no cell of its callers but those of its `mut` arguments and that of the struct that it makes. -/
structure Frame (κ : Ctx) (s S : Array Value) : Prop where
  grown : GrownBut κ.me κ.left s
  grown' : GrownBut κ.me κ.right S
  left : ∀ l, l < κ.left.size → l ∉ κ.cells → κ.me ≠ some l → s[l]? = κ.left[l]?
  right : ∀ l, l < κ.right.size → l ∉ κ.cells → κ.me ≠ some l → S[l]? = κ.right[l]?

theorem Frame.size {s S : Array Value} (f : Frame κ s S) : κ.left.size ≤ s.size := f.grown.size

theorem Frame.size' {s S : Array Value} (f : Frame κ s S) : κ.right.size ≤ S.size := f.grown'.size

/-- What the stores of both runs keep. -/
def Both (κ : Ctx) (a A s S : Array Value) : Prop := GrownBut κ.me a s ∧ GrownBut κ.me A S

theorem Both.refl {s S : Array Value} : Both κ s S s S := ⟨.refl, .refl⟩

theorem Both.trans {a A s S s' S' : Array Value} (x : Both κ a A s S) (y : Both κ s S s' S') : Both κ a A s' S' :=
  ⟨x.1.trans y.1, x.2.trans y.2⟩

theorem Both.of {s S s' S' : Array Value} (g : Grown s s') (G : Grown S S') : Both κ s S s' S' := ⟨g.but, G.but⟩

/-- The variables `env` of a call: its parameters and its own. -/
structure In (κ : Ctx) (env : Env) : Prop where
  cells : ∀ l ∈ Ended.cells env, l ∈ κ.cells ∨ κ.left.size ≤ l
  owned : ∀ l, Owned env l → κ.left.size ≤ l
  under : ∃ ext, env = ext ++ ("$frame", κ.mark) :: κ.bound
  mine : ∀ p ∈ env, p.2.conv = some .out → κ.me = some p.2.ref.loc ∧ p.2.ref.path = []
  others : ∀ p ∈ env, p.1 ≠ "$frame" → lent p.2 = true → p.2.conv ≠ some .out → κ.me ≠ some p.2.ref.loc
  once : env.Pairwise fun p p' => ¬ (p.2.conv = some .out ∧ p'.2.conv = some .out)

/-- The struct that an initializer has made has the parts that it must have. -/
def Made (κ : Ctx) (s S : Array Value) : Prop := ∀ t, κ.exit.made = some t → ∃ p, κ.bound.head? = some p ∧ Lent s S t p.2.ref

/-- What a `return` gives in both runs, in a block that started with the stores `a` and `A`. -/
def Back (κ : Ctx) (a A : Array Value) : RetPost := fun r r' s S => Both κ a A s.store S.store ∧ ∃ w, r = .value w ∧ r' = .value w ∧ Flat w ∧
  ((∀ l ∈ κ.cells, Same s.store S.store l) ∧ Made κ s.store S.store) ∧ Frame κ s.store S.store

/-- How a block that starts in the variables `env` leaves them in both runs. -/
def Left (κ : Ctx) (a : After) (env : Env) (k K : Array Value) : Post Env Env := fun e E s S => ∃ h, a = some h ∧ E = e ∧ (∃ ext, e = ext ++ env) ∧
  Scope s.store S.store h e ∧ In κ e ∧ Frame κ s.store S.store ∧ Both κ k K s.store S.store

def BlockOk (q : Program) (n : Nat) : Prop := ∀ {κ : Ctx} {env : Env} {h : Held} {b :
    List Stmt} {a : After} {s S : St}
  {t T : Thunk (List Name)}, block q κ.exit h b = some a → Good s S → Scope s.store S.store h env → In κ env → Frame κ s.store S.store →
  Sim t T (execBlock q n false env b) (fun N => execBlock (stripProgram q) N false env (stripBlock b)) s S
    (Left κ a env s.store S.store) (Back κ s.store S.store)

theorem Frame.next (f : Frame κ s.store S.store) (i : In κ env) (size : Grown s.store s'.store) (size' : Grown S.store S'.store)
    (left : ∀ l, l < s.store.size → l ∉ cells env → s'.store[l]? = s.store[l]?)
    (right : ∀ l, l < S.store.size → l ∉ cells env → S'.store[l]? = S.store[l]?) : Frame κ s'.store S'.store where
  grown := f.grown.trans size.but
  grown' := f.grown'.trans size'.but
  left l lt no me := (left l (Nat.lt_of_lt_of_le lt f.size) fun h => (i.cells l h).elim no fun h => by omega).trans
    (f.left l lt no me)
  right l lt no me := (right l (Nat.lt_of_lt_of_le lt f.size') fun h => (i.cells l h).elim no fun h => by
    have := κ.size
    omega).trans (f.right l lt no me)

theorem Moves.frame (m : Moves h h' env s.store S.store s'.store S'.store) (sc : Scope s.store S.store h env) (i : In κ env)
    (f : Frame κ s.store S.store) : Frame κ s'.store S'.store :=
  f.next i m.grown m.grown' (fun l lt no => m.left l lt fun h => no (held_sub sc l h)) fun l lt no =>
    m.right l lt fun h => no (held_sub sc l h)

theorem Purged.back {k K : Array Value} {r r' : Result} (o : ∀ l, Owned env l → κ.left.size ≤ l) (b : Back κ k K r r' s S) {a A : Array Value}
    (p : Purged (Owned env) s.store a) (P : Purged (Owned env) S.store A) : Back κ k K r r' { s with store := a } { S with store := A } := by
  obtain ⟨le, w, e, e', f, same, fr⟩ := b
  have no : ∀ l, l < κ.left.size → ¬ Owned env l := fun l lt h => by have := o l h; omega
  refine ⟨le.trans (.of p.grown P.grown), w, e, e', f, ⟨fun l hl => ?_, fun t k => ?_⟩, ?_⟩
  · obtain ⟨v, f, x, y⟩ := same.1 l hl
    exact ⟨v, f, (p.rest l (no l (κ.small l hl))).trans x, (P.rest l (no l (κ.small l hl))).trans y⟩
  · obtain ⟨b, h, l⟩ := same.2 t k
    exact ⟨b, h, l.grown p.grown P.grown⟩
  · exact ⟨fr.grown.trans p.grown.but, fr.grown'.trans P.grown.but,
      fun l lt hl me => (p.rest l (no l lt)).trans (fr.left l lt hl me),
      fun l lt hl me => (P.rest l (no l (κ.size ▸ lt))).trans (fr.right l lt hl me)⟩

/-- The variables under some that a block declares. -/
theorem Scope.under {s S : Array Value} : ∀ {ext : Env} {h : Held}, Scope s S h (ext ++ env) →
    ∃ h₁ h₂, h = h₁ ++ h₂ ∧ Scope s S h₂ env
  | [], h, sc => ⟨[], h, rfl, sc⟩
  | p :: ext, h, sc => by
    cases sc with
    | mark b o sc => exact sc.under
    | var _ _ _ _ _ _ _ _ sc =>
      obtain ⟨h₁, h₂, rfl, sc'⟩ := sc.under
      exact ⟨_ :: h₁, h₂, rfl, sc'⟩
    | lent _ _ _ _ _ _ _ sc =>
      obtain ⟨h₁, h₂, rfl, sc'⟩ := sc.under
      exact ⟨_ :: h₁, h₂, rfl, sc'⟩

theorem ends_same {s S : Array Value} : ∀ {muts : List Bool} {h : Held} {env : Env}, Scope s S h env → (∀ p ∈ env, p.1 ≠ "$frame") →
    ((muts.zip h).all fun (m, _, c) => !m || c.full) = true → ∀ l ∈ mutCells muts env, Same s S l
  | [], _, env, _, _, _, l, hl => by simp [mutCells] at hl
  | m :: muts, h, env, sc, named, k, l, hl => by
    cases sc with
    | nil => simp [mutCells] at hl
    | mark b o sc => exact absurd rfl (named _ (.head _))
    | @var h env x c b hx hp ha ty own lt same hn sc =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at k
      rw [mutCells, List.mem_append] at hl
      rcases hl with hl | hl
      · cases m with
        | false => cases hl
        | true =>
          simp only [ite_true, List.mem_singleton] at hl
          subst hl
          exact same (by simpa using k.1)
      · exact ends_same sc (fun p hp => named p (.tail _ hp)) k.2 l hl
    | @lent h env x c t b hx ha ho hb hc ht hv sc =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, hc.1, Bool.or_false] at k
      rw [mutCells, show m = false by simpa using k.1] at hl
      exact ends_same sc (fun p hp => named p (.tail _ hp)) k.2 l (by simpa using hl)

theorem Ctx.ends (i : In κ env) {s S : Array Value} (sc : Scope s S h env) (k : Ended.ends κ.exit h = true) :
    (∀ l ∈ κ.cells, Same s S l) ∧ Made κ s S := by
  obtain ⟨ext, rfl⟩ := i.under
  obtain ⟨h₁, h₂, rfl, sc'⟩ := sc.under
  clear sc
  cases sc' with
  | var hx => exact absurd rfl hx
  | lent hx => exact absurd rfl hx
  | mark b o sc =>
    have len : h₂.length = κ.exit.muts.length := by
      rw [← κ.length, ← sc.length]
      congr 1
      exact List.filter_eq_self.mpr fun p hp => by simpa using κ.named p hp
    unfold Ended.ends at k
    simp only [show (h₁ ++ h₂).length - κ.exit.muts.length = h₁.length by rw [List.length_append]; omega, List.drop_left, Bool.and_eq_true] at k
    refine ⟨ends_same sc κ.named k.1, fun t made => ?_⟩
    have k := k.2
    rw [made] at k
    have named := κ.named
    generalize κ.bound = bound at sc named ⊢
    cases sc with
    | nil => simp at k
    | mark => exact absurd rfl (named _ (.head _))
    | var _ _ _ _ hw => simp [hw.1] at k
    | lent _ _ _ _ _ ht hv =>
      simp only [Option.all_some, List.head?_cons, Option.any_some, beq_iff_eq] at k
      rw [ht] at k
      cases k
      exact ⟨_, rfl, hv⟩

end MojoGrimoire.Soundness.Ended
