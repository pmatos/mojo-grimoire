import MojoGrimoireProofs.Soundness.Ended.Check
import MojoGrimoireProofs.Soundness.Ended.Simulation

/-!
The variables of the two runs in memory (`Scope`): each is a cell of its own,
the same one in both runs, and those that the check says hold a value hold the
same one.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {t T : Thunk (List Name)}

/-- Whether the variable is a struct, which it borrows. -/
def lent (b : Binding) : Bool := b.ty matches .struct _

/-- The cells of the variables of `env`, but for the mark of a body and structs. -/
def cells (env : Env) : List Nat := (env.filter fun p => p.1 != "$frame" && !lent p.2).map (·.2.ref.loc)

theorem cells_mark (b : Binding) (env : Env) : cells (("$frame", b) :: env) = cells env := by simp [cells]

theorem cells_cons {x : Name} (hx : x ≠ "$frame") {b : Binding} (own : lent b = false) (env : Env) :
    cells ((x, b) :: env) = b.ref.loc :: cells env := by simp [cells, hx, own]

theorem cells_lent {x : Name} {b : Binding} (l : lent b = true) (env : Env) : cells ((x, b) :: env) = cells env := by
  simp [cells, l]

theorem mem_cells {p : Name × Binding} {env : Env} (hp : p ∈ env) (hx : p.1 ≠ "$frame") (own : lent p.2 = false) :
    p.2.ref.loc ∈ cells env := by
  unfold cells
  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hx, own]⟩, rfl⟩

/-- A value that a variable may hold: no literal that waits for its type. -/
def Kept (v : Value) : Prop := Flat v ∧ v.narrow = v

/-- Both stores hold the same value with no parts in the cell `l`. -/
def Same (s S : Array Value) (l : Nat) : Prop := ∃ v, Kept v ∧ s[l]? = some v ∧ S[l]? = some v

/-- The value has the parts `t`: each number and truth value is kept as a variable would keep it. -/
def Fits : Parts → Value → Prop
  | .leaf full, v => if full then Kept v else v = .uninit
  | .done s, v => v = .struct s []
  | .field f a r, v => ∃ s w fs, v = .struct s ((f, w) :: fs) ∧ Fits a w ∧ Fits r (.struct s fs)

/-- Both stores hold the same struct in the cell of the place `r`, and there a value with the parts `t`. -/
def Lent (s S : Array Value) (t : Parts) (r : Ref) : Prop :=
  ∃ v w, s[r.loc]? = some v ∧ S[r.loc]? = some v ∧ isStruct v = true ∧ v.get r.path = some w ∧ Fits t w

theorem Lent.grown {s S s' S' : Array Value} {t : Parts} {r : Ref} (h : Lent s S t r) (g : Grown s s') (G : Grown S S') :
    Lent s' S' t r := by
  obtain ⟨v, w, a, b, is, rest⟩ := h
  exact ⟨v, w, g.lent a is, G.lent b is, is, rest⟩

/-- The variables `h` are those of `env`, each in a cell of its own, and those that `h` says hold a value
hold the same one in both stores. A struct is borrowed. -/
inductive Scope (s S : Array Value) : Held → Env → Prop
  | nil : Scope s S [] []
  | mark {h : Held} {env : Env} (b : Binding) : b.owned = false → Scope s S h env → Scope s S h (("$frame", b) :: env)
  | var {h : Held} {env : Env} {x : Name} {c : Slot} {b : Binding} : x ≠ "$frame" → b.ref.path = [] →
      b.alias = false → (c.list = true → ∃ u, b.ty = .list u) → c.parts = none ∧ lent b = false →
      Loose s b.ref.loc ∧ Loose S b.ref.loc →
      (c.full = true → Same s S b.ref.loc) → b.ref.loc ∉ cells env →
      Scope s S h env → Scope s S ((x, c) :: h) ((x, b) :: env)
  | lent {h : Held} {env : Env} {x : Name} {c : Slot} {t : Parts} {b : Binding} : x ≠ "$frame" → b.alias = false → b.owned = false →
      Ended.lent b = true → c.full = false ∧ c.list = false ∧ c.mine = (b.conv == some .out) → c.parts = some t → Lent s S t b.ref →
      Scope s S h env → Scope s S ((x, c) :: h) ((x, b) :: env)

/-- The cells of the variables that hold values. -/
def held : Held → Env → List Nat
  | _, [] => []
  | [], _ :: _ => []
  | (y, c) :: h, (x, b) :: env =>
    if x = "$frame" then held ((y, c) :: h) env else (if c.full then [b.ref.loc] else []) ++ held h env

theorem held_mark (h : Held) (b : Binding) (env : Env) : held h (("$frame", b) :: env) = held h env := by
  cases h <;> simp [held]
  cases env <;> simp [held]

variable {s S s' S' : Array Value} {h : Held} {env : Env}

theorem held_sub (sc : Scope s S h env) : ∀ l ∈ held h env, l ∈ cells env := by
  induction sc with
  | nil => simp [held]
  | mark b _ sc ih => rw [held_mark, cells_mark]; exact ih
  | @var h env x c b hx hp ha ht hw hl hs hn sc ih =>
    intro l hl
    simp only [held, hx, ite_false, List.mem_append] at hl
    rw [cells_cons hx hw.2]
    rcases hl with hl | hl
    · split at hl <;> simp_all
    · exact List.mem_cons_of_mem _ (ih l hl)
  | @lent h env x c t b hx ha ho hb hc ht hv sc ih =>
    intro l hl
    simp only [held, hx, ite_false, hc.1, Bool.false_eq_true, List.nil_append] at hl
    rw [cells_lent hb]
    exact ih l hl

theorem Scope.same (sc : Scope s S h env) : ∀ l ∈ held h env, Same s S l := by
  induction sc with
  | nil => simp [held]
  | mark b _ sc ih => rw [held_mark]; exact ih
  | @var h env x c b hx hp ha ht hw hl hs hn sc ih =>
    intro l hl
    simp only [held, hx, ite_false, List.mem_append] at hl
    rcases hl with hl | hl
    · split at hl <;> simp_all
    · exact ih l hl
  | @lent h env x c t b hx ha ho hb hc ht hv sc ih =>
    intro l hl
    simp only [held, hx, ite_false, hc.1, Bool.false_eq_true, List.nil_append] at hl
    exact ih l hl

theorem Scope.lt (sc : Scope s S h env) : ∀ l ∈ cells env, l < s.size := by
  induction sc with
  | nil => simp [cells]
  | mark b _ sc ih => rw [cells_mark]; exact ih
  | @var h env x c b hx hp ha ht hw hl hs hn sc ih =>
    rw [cells_cons hx hw.2]
    intro l h
    rcases List.mem_cons.mp h with rfl | h
    · exact hl.1.lt
    · exact ih l h
  | @lent h env x c t b hx ha ho hb hc ht hv sc ih => rw [cells_lent hb]; exact ih

/-- No cell of a variable holds a struct. -/
theorem Scope.loose (sc : Scope s S h env) : ∀ l ∈ cells env, Loose s l ∧ Loose S l := by
  induction sc with
  | nil => simp [cells]
  | mark b _ sc ih => rw [cells_mark]; exact ih
  | @var h env x c b hx hp ha ht hw hl hs hn sc ih =>
    rw [cells_cons hx hw.2]
    intro l h
    rcases List.mem_cons.mp h with rfl | h
    · exact hl
    · exact ih l h
  | @lent h env x c t b hx ha ho hb hc ht hv sc ih => rw [cells_lent hb]; exact ih

/-- Other stores that keep what the variables hold. -/
theorem Scope.keep (sc : Scope s S h env) (g : Grown s s') (G : Grown S S')
    (same : ∀ l ∈ held h env, Same s' S' l) : Scope s' S' h env := by
  induction sc with
  | nil => exact .nil
  | mark b o sc ih => rw [held_mark] at same; exact .mark b o (ih same)
  | @var h env x c b hx hp ha ht hw hl hs hn sc ih =>
    simp only [held, hx, ite_false, List.mem_append] at same
    exact .var hx hp ha ht hw ⟨g.loose hl.1, G.loose hl.2⟩ (fun hc => same _ (.inl (by simp [hc]))) hn (ih fun l hl => same l (.inr hl))
  | @lent h env x c t b hx ha ho hb hc ht hv sc ih =>
    simp only [held, hx, ite_false, hc.1, Bool.false_eq_true, List.nil_append] at same
    exact .lent hx ha ho hb hc ht (hv.grown g G) (ih same)

theorem Scope.length (sc : Scope s S h env) : (env.filter (·.1 != "$frame")).length = h.length := by
  induction sc with
  | nil => rfl
  | mark b _ sc ih => simpa using ih
  | @var h env x c b hx hp ha ht hw hl hs hn sc ih => simpa [hx] using ih
  | @lent h env x c t b hx ha ho hb hc ht hv sc ih => simpa [hx] using ih

theorem Scope.bound (sc : Scope s S h env) : ∀ x b, (x, b) ∈ env → x ≠ "$frame" → Ended.lent b = false →
    b.ref.path = [] ∧ b.ref.loc ∈ cells env := by
  intro x b hb hx own
  refine ⟨?_, ?_⟩
  · induction sc with
    | nil => simp at hb
    | mark b _ sc ih =>
      rcases List.mem_cons.mp hb with e | hb
      · cases e; exact (hx rfl).elim
      · exact ih hb
    | @var h env y c b' hy hp ha ht hw hl hs hn sc ih =>
      rcases List.mem_cons.mp hb with e | hb
      · cases e; exact hp
      · exact ih hb
    | @lent h env y c t b' hy ha ho hl hc ht hv sc ih =>
      rcases List.mem_cons.mp hb with e | hb
      · cases e; rw [hl] at own; cases own
      · exact ih hb
  · exact mem_cells hb hx own

theorem full_cons (y : Name) (c : Slot) (h : Held) (x : Name) :
    Held.full ((y, c) :: h) x = if x == y then if c.parts.isSome then none else some c.full else h.full x := rfl

theorem parts_cons (y : Name) (c : Slot) (h : Held) (x : Name) :
    Held.parts ((y, c) :: h) x = if x == y then c.parts else h.parts x := rfl

theorem mine_cons (y : Name) (c : Slot) (h : Held) (x : Name) :
    Held.mine ((y, c) :: h) x = if x == y then c.mine else h.mine x := rfl

theorem list_cons (y : Name) (c : Slot) (h : Held) (x : Name) :
    Held.list ((y, c) :: h) x = if x == y then c.list else h.list x := rfl

/-- Where the check knows a variable, the runs find it. -/
theorem Scope.lookup (sc : Scope s S h env) {x : Name} {c : Bool} (k : h.full x = some c) :
    ∃ b, env.lookup x = some b ∧ b.ref.path = [] ∧ b.alias = false ∧ b.ref.loc ∈ cells env ∧
      (c = true → b.ref.loc ∈ held h env) ∧ x ≠ "$frame" := by
  induction sc with
  | nil => simp [Held.full] at k
  | @mark h env b _ sc ih =>
    obtain ⟨b', e, p, a, m, hc, hx⟩ := ih k
    refine ⟨b', ?_, p, a, by rwa [cells_mark], by rwa [held_mark], hx⟩
    rw [List.lookup_cons, show (x == "$frame") = false by simpa using hx]
    exact e
  | @var h env y c' b hy hp ha ht hw hl hs hn sc ih =>
    rw [full_cons] at k
    rw [List.lookup_cons]
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, ite_true, hw.1, Option.isSome_none, Bool.false_eq_true, ite_false] at k ⊢
      cases k
      exact ⟨b, rfl, hp, ha, by simp [cells_cons hy hw.2], fun hc => by simp [held, hy, hc], hy⟩
    · rw [show (x == y) = false by simpa using e] at k ⊢
      obtain ⟨b', e, p, a, m, hc, hx⟩ := ih k
      exact ⟨b', e, p, a, by simp [cells_cons hy hw.2, m], fun h => by simp [held, hy, hc h], hx⟩
  | @lent h env y c' t b hy ha ho hb hc ht hv sc ih =>
    rw [full_cons] at k
    rw [List.lookup_cons]
    by_cases e : x = y
    · subst e
      simp [ht] at k
    · rw [show (x == y) = false by simpa using e] at k ⊢
      obtain ⟨b', e, p, a, m, h', hx⟩ := ih k
      exact ⟨b', e, p, a, by rwa [cells_lent hb], fun h => by simp [held, hy, h' h], hx⟩

/-- A variable that the check knows as no struct is none. -/
theorem Scope.owns (sc : Scope s S h env) {x : Name} {c : Bool} (k : h.full x = some c) {b : Binding}
    (look : env.lookup x = some b) : Ended.lent b = false := by
  have hx : x ≠ "$frame" := by obtain ⟨_, -, -, -, -, -, hx⟩ := sc.lookup k; exact hx
  induction sc with
  | nil => simp at look
  | @mark h env b _ sc ih =>
    rw [List.lookup_cons, show (x == "$frame") = false by simpa using hx] at look
    exact ih k look
  | @var h env y c' b' hy hp ha ht hw hl hs hn sc ih =>
    rw [full_cons] at k
    rw [List.lookup_cons] at look
    by_cases e : x = y
    · subst e; simp only [beq_self_eq_true, Option.some.injEq] at look; exact look ▸ hw.2
    · rw [show (x == y) = false by simpa using e] at k look
      exact ih k look
  | @lent h env y c' t b hy ha ho hb hc ht hv sc ih =>
    rw [full_cons] at k
    rw [List.lookup_cons] at look
    by_cases e : x = y
    · subst e; simp [ht] at k
    · rw [show (x == y) = false by simpa using e] at k look
      exact ih k look

/-- Where the check knows a struct, the runs find it. -/
theorem Scope.struct (sc : Scope s S h env) {x : Name} {t : Parts} (k : h.parts x = some t) :
    ∃ b, env.lookup x = some b ∧ b.alias = false ∧ Ended.lent b = true ∧ Lent s S t b.ref ∧ x ≠ "$frame" := by
  induction sc with
  | nil => simp [Held.parts] at k
  | @mark h env b _ sc ih =>
    obtain ⟨b', e, a, l, v, hx⟩ := ih k
    refine ⟨b', ?_, a, l, v, hx⟩
    rw [List.lookup_cons, show (x == "$frame") = false by simpa using hx]
    exact e
  | @var h env y c' b hy hp ha ht hw hl hs hn sc ih =>
    rw [parts_cons] at k
    rw [List.lookup_cons]
    by_cases e : x = y
    · subst e; simp [hw.1] at k
    · rw [show (x == y) = false by simpa using e] at k ⊢
      exact ih k
  | @lent h env y c' t' b hy ha ho hb hc ht hv sc ih =>
    rw [parts_cons] at k
    rw [List.lookup_cons]
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, ite_true, ht, Option.some.injEq] at k ⊢
      subst k
      exact ⟨b, rfl, ha, hb, hv, hy⟩
    · rw [show (x == y) = false by simpa using e] at k ⊢
      exact ih k

/-- A variable that the check knows as a list has such a type in the runs. -/
theorem Scope.isList (sc : Scope s S h env) {x : Name} (k : h.list x = true) :
    ∃ b u, env.lookup x = some b ∧ b.ty = .list u := by
  induction sc with
  | nil => simp [Held.list] at k
  | @mark h env b _ sc ih =>
    obtain ⟨b', u, e, ty⟩ := ih k
    have hx : x ≠ "$frame" := by
      rintro rfl
      clear ih e
      induction sc with
      | nil => simp [Held.list] at k
      | mark _ _ _ ih => exact ih k
      | @var _ _ y _ _ hy _ _ _ _ _ _ _ _ ih =>
        rw [list_cons, show ("$frame" == y) = false by simpa using hy.symm] at k
        exact ih k
      | @lent _ _ y _ _ _ hy _ _ _ _ _ _ _ ih =>
        rw [list_cons, show ("$frame" == y) = false by simpa using hy.symm] at k
        exact ih k
    rw [List.lookup_cons, show (x == "$frame") = false by simpa using hx]
    exact ⟨b', u, e, ty⟩
  | @var h env y c' b hy hp ha ht hw hl hs hn sc ih =>
    rw [list_cons] at k
    rw [List.lookup_cons]
    by_cases e : (x == y) = true
    · rw [e] at k ⊢
      obtain ⟨u, ty⟩ := ht k
      exact ⟨b, u, rfl, ty⟩
    · simp only [e, Bool.false_eq_true, ite_false] at k ⊢
      exact ih k
  | @lent h env y c' t b hy ha ho hb hc ht hv sc ih =>
    rw [list_cons] at k
    rw [List.lookup_cons]
    by_cases e : (x == y) = true
    · rw [e] at k; simp [hc.2] at k
    · simp only [e, Bool.false_eq_true, ite_false] at k ⊢
      exact ih k

theorem set_length (x : Name) (c : Bool) (h : Held) : (set x c h).length = h.length := by
  induction h with
  | nil => rfl
  | cons p h ih => obtain ⟨y, d⟩ := p; simp only [set]; split <;> simp [ih]

theorem mem_of_lookup {x : Name} {b : Binding} : ∀ {env : Env}, env.lookup x = some b → (x, b) ∈ env
  | [], k => by simp at k
  | (y, b') :: env, k => by
    rw [List.lookup_cons] at k
    by_cases e : x = y
    · subst e; simp at k; simp [k]
    · rw [show (x == y) = false by simpa using e] at k
      exact List.mem_cons_of_mem _ (mem_of_lookup k)

/-- The scope once the variable `x` has another value, or none. -/
theorem Scope.set (sc : Scope s S h env) {x : Name} {b : Binding} (k : env.lookup x = some b)
    (hx : x ≠ "$frame") (own : Ended.lent b = false) (c : Bool) (g : Grown s s') (G : Grown S S') (new : c = true → Same s' S' b.ref.loc)
    (same : ∀ l, l ≠ b.ref.loc → l ∈ held h env → Same s' S' l) :
    Scope s' S' (Ended.set x c h) env ∧ (∀ l ∈ held (Ended.set x c h) env, l ∈ held h env ∧ l ≠ b.ref.loc ∨ c = true ∧ l = b.ref.loc) := by
  induction sc with
  | nil => simp at k
  | @mark h env b' o sc ih =>
    rw [List.lookup_cons, show (x == "$frame") = false by simpa using hx] at k
    rw [held_mark] at same
    obtain ⟨a, b⟩ := ih k same
    exact ⟨.mark b' o a, by rwa [held_mark, held_mark]⟩
  | @var h env y c' b' hy hp ha ht hw hl hs hn sc ih =>
    rw [List.lookup_cons] at k
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at k
      subst k
      have apart : ∀ l ∈ held h env, l ≠ b'.ref.loc := fun l hl e => hn (e ▸ held_sub sc l hl)
      simp only [Ended.set, beq_self_eq_true, ite_true]
      refine ⟨.var hy hp ha ht hw ⟨g.loose hl.1, G.loose hl.2⟩ new hn (sc.keep g G fun l hl => same l (apart l hl) (by simp [held, hy, hl])), ?_⟩
      intro l hl
      simp only [held, hy, ite_false, List.mem_append] at hl ⊢
      rcases hl with hl | hl
      · split at hl <;> simp_all
      · exact .inl ⟨.inr hl, apart l hl⟩
    · have e' : (x == y) = false := by simpa using e
      rw [e'] at k
      simp only [held, hy, ite_false, List.mem_append] at same
      obtain ⟨a, b1⟩ := ih k fun l hn hl => same l hn (.inr hl)
      have mem : b.ref.loc ∈ cells env := mem_cells (mem_of_lookup k) hx own
      have ne : b'.ref.loc ≠ b.ref.loc := fun e => hn (e ▸ mem)
      simp only [Ended.set, e', Bool.false_eq_true, ite_false]
      refine ⟨.var hy hp ha ht hw ⟨g.loose hl.1, G.loose hl.2⟩ (fun hc => same _ ne (.inl (by simp [hc]))) hn a, ?_⟩
      intro l hl
      simp only [held, hy, ite_false, List.mem_append] at hl ⊢
      rcases hl with hl | hl
      · split at hl
        · rename_i hc
          have : l = b'.ref.loc := by simpa using hl
          subst this
          exact .inl ⟨.inl (by simp [hc]), ne⟩
        · simp at hl
      · rcases b1 l hl with ⟨h1, h2⟩ | h1
        · exact .inl ⟨.inr h1, h2⟩
        · exact .inr h1
  | @lent h env y c' t b' hy ha ho hb hc ht hv sc ih =>
    rw [List.lookup_cons] at k
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at k
      subst k
      rw [hb] at own; cases own
    · have e' : (x == y) = false := by simpa using e
      rw [e'] at k
      simp only [held, hy, ite_false, hc.1, Bool.false_eq_true, List.nil_append] at same
      obtain ⟨a, b1⟩ := ih k same
      simp only [Ended.set, e', Bool.false_eq_true, ite_false]
      refine ⟨.lent hy ha ho hb hc ht (hv.grown g G) a, ?_⟩
      simpa only [held, hy, ite_false, hc.1, Bool.false_eq_true, List.nil_append] using b1

/-- A state that says less. -/
theorem Scope.join {a b : Held} (sa : Scope s S a env) (same : names a = names b) :
    Scope s S (join a b) env := by
  induction sa generalizing b with
  | nil => simp [names] at same; subst same; exact .nil
  | mark b' o sc ih => exact .mark b' o (ih same)
  | @var h env y c' b' hy hp ha ht hw hl hs hn sc ih =>
    cases b with
    | nil => simp [names] at same
    | cons q b =>
      obtain ⟨z, d⟩ := q
      simp only [names, List.map_cons, List.cons.injEq] at same
      exact .var hy hp ha (fun hc => ht (by simp_all)) hw hl (fun hc => hs (by simp_all)) hn (ih same.2)
  | @lent h env y c' t b' hy ha ho hb hc ht hv sc ih =>
    cases b with
    | nil => simp [names] at same
    | cons q b =>
      obtain ⟨z, d⟩ := q
      simp only [names, List.map_cons, List.cons.injEq] at same
      exact .lent hy ha ho hb ⟨by simp [hc.1], by simp [hc.2.1], hc.2.2⟩ ht hv (ih same.2)

theorem join_comm {a b : Held} (same : names a = names b) : join a b = join b a := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [join, names]
  | cons p a ih =>
    cases b with
    | nil => simp [names] at same
    | cons q b =>
      simp only [names, List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
      simp only [join, List.zipWith_cons_cons] at ih ⊢
      rw [ih same.2, same.1.1, same.1.2.1, same.1.2.2, Bool.and_comm p.2.full, Bool.and_comm p.2.list]

end MojoGrimoire.Soundness.Ended
