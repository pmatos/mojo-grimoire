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

/-- The cells of the variables of `env`, but for the mark of a body. -/
def cells (env : Env) : List Nat := (env.filter (·.1 != "$frame")).map (·.2.ref.loc)

theorem cells_mark (b : Binding) (env : Env) : cells (("$frame", b) :: env) = cells env := by simp [cells]

theorem cells_cons {x : Name} (hx : x ≠ "$frame") (b : Binding) (env : Env) :
    cells ((x, b) :: env) = b.ref.loc :: cells env := by simp [cells, hx]

/-- A value that a variable may hold: no literal that waits for its type. -/
def Kept (v : Value) : Prop := Flat v ∧ v.narrow = v

/-- Both stores hold the same value with no parts in the cell `l`. -/
def Same (s S : Array Value) (l : Nat) : Prop := ∃ v, Kept v ∧ s[l]? = some v ∧ S[l]? = some v

/-- The variables `h` are those of `env`, each in a cell of its own, and those that `h` says hold a value
hold the same one in both stores. -/
inductive Scope (s S : Array Value) : Held → Env → Prop
  | nil : Scope s S [] []
  | mark {h : Held} {env : Env} (b : Binding) : b.owned = false → Scope s S h env → Scope s S h (("$frame", b) :: env)
  | var {h : Held} {env : Env} {x : Name} {c : Slot} {b : Binding} : x ≠ "$frame" → b.ref.path = [] →
      b.alias = false → (c.list = true → ∃ u, b.ty = .list u) → b.ref.loc < s.size →
      (c.full = true → Same s S b.ref.loc) → b.ref.loc ∉ cells env →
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
  | @var h env x c b hx hp ha ht hl hs hn sc ih =>
    intro l hl
    simp only [held, hx, ite_false, List.mem_append] at hl
    rw [cells_cons hx]
    rcases hl with hl | hl
    · split at hl <;> simp_all
    · exact List.mem_cons_of_mem _ (ih l hl)

theorem Scope.same (sc : Scope s S h env) : ∀ l ∈ held h env, Same s S l := by
  induction sc with
  | nil => simp [held]
  | mark b _ sc ih => rw [held_mark]; exact ih
  | @var h env x c b hx hp ha ht hl hs hn sc ih =>
    intro l hl
    simp only [held, hx, ite_false, List.mem_append] at hl
    rcases hl with hl | hl
    · split at hl <;> simp_all
    · exact ih l hl

theorem Scope.lt (sc : Scope s S h env) : ∀ l ∈ cells env, l < s.size := by
  induction sc with
  | nil => simp [cells]
  | mark b _ sc ih => rw [cells_mark]; exact ih
  | @var h env x c b hx hp ha ht hl hs hn sc ih =>
    rw [cells_cons hx]
    intro l h
    rcases List.mem_cons.mp h with rfl | h
    · exact hl
    · exact ih l h

/-- Other stores that keep what the variables hold. -/
theorem Scope.keep (sc : Scope s S h env) (size : s.size ≤ s'.size)
    (same : ∀ l ∈ held h env, Same s' S' l) : Scope s' S' h env := by
  induction sc with
  | nil => exact .nil
  | mark b o sc ih => rw [held_mark] at same; exact .mark b o (ih same)
  | @var h env x c b hx hp ha ht hl hs hn sc ih =>
    simp only [held, hx, ite_false, List.mem_append] at same
    exact .var hx hp ha ht (by omega) (fun hc => same _ (.inl (by simp [hc]))) hn (ih fun l hl => same l (.inr hl))

theorem Scope.length (sc : Scope s S h env) : (env.filter (·.1 != "$frame")).length = h.length := by
  induction sc with
  | nil => rfl
  | mark b _ sc ih => simpa using ih
  | @var h env x c b hx hp ha ht hl hs hn sc ih => simp [hx, ih]

theorem Scope.bound (sc : Scope s S h env) : ∀ x b, (x, b) ∈ env → x ≠ "$frame" →
    b.ref.path = [] ∧ b.ref.loc ∈ cells env := by
  intro x b hb hx
  refine ⟨?_, ?_⟩
  · induction sc with
    | nil => simp at hb
    | mark b _ sc ih =>
      rcases List.mem_cons.mp hb with e | hb
      · cases e; exact (hx rfl).elim
      · exact ih hb
    | @var h env y c b' hy hp ha ht hl hs hn sc ih =>
      rcases List.mem_cons.mp hb with e | hb
      · cases e; exact hp
      · exact ih hb
  · simp only [cells, List.mem_map, List.mem_filter]
    exact ⟨(x, b), ⟨hb, by simpa using hx⟩, rfl⟩

theorem full_cons (y : Name) (c : Slot) (h : Held) (x : Name) :
    Held.full ((y, c) :: h) x = if x == y then some c.full else h.full x := rfl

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
  | @var h env y c' b hy hp ha ht hl hs hn sc ih =>
    rw [full_cons] at k
    rw [List.lookup_cons]
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, ite_true] at k ⊢
      cases k
      exact ⟨b, rfl, hp, ha, by simp [cells_cons hy], fun hc => by simp [held, hy, hc], hy⟩
    · rw [show (x == y) = false by simpa using e] at k ⊢
      obtain ⟨b', e, p, a, m, hc, hx⟩ := ih k
      exact ⟨b', e, p, a, by simp [cells_cons hy, m], fun h => by simp [held, hy, hc h], hx⟩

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
      | @var _ _ y _ _ hy _ _ _ _ _ _ _ ih =>
        rw [list_cons, show ("$frame" == y) = false by simpa using hy.symm] at k
        exact ih k
    rw [List.lookup_cons, show (x == "$frame") = false by simpa using hx]
    exact ⟨b', u, e, ty⟩
  | @var h env y c' b hy hp ha ht hl hs hn sc ih =>
    rw [list_cons] at k
    rw [List.lookup_cons]
    by_cases e : (x == y) = true
    · rw [e] at k ⊢
      obtain ⟨u, ty⟩ := ht k
      exact ⟨b, u, rfl, ty⟩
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
    (hx : x ≠ "$frame") (c : Bool) (size : s'.size = s.size) (new : c = true → Same s' S' b.ref.loc)
    (same : ∀ l, l ≠ b.ref.loc → l ∈ held h env → Same s' S' l) :
    Scope s' S' (Ended.set x c h) env ∧ (∀ l ∈ held (Ended.set x c h) env, l ∈ held h env ∧ l ≠ b.ref.loc ∨ c = true ∧ l = b.ref.loc) := by
  induction sc with
  | nil => simp at k
  | @mark h env b' o sc ih =>
    rw [List.lookup_cons, show (x == "$frame") = false by simpa using hx] at k
    rw [held_mark] at same
    obtain ⟨a, b⟩ := ih k same
    exact ⟨.mark b' o a, by rwa [held_mark, held_mark]⟩
  | @var h env y c' b' hy hp ha ht hl hs hn sc ih =>
    rw [List.lookup_cons] at k
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at k
      subst k
      have apart : ∀ l ∈ held h env, l ≠ b'.ref.loc := fun l hl e => hn (e ▸ held_sub sc l hl)
      simp only [Ended.set, beq_self_eq_true, ite_true]
      refine ⟨.var hy hp ha ht (by omega) new hn (sc.keep (by omega) fun l hl => same l (apart l hl) (by simp [held, hy, hl])), ?_⟩
      intro l hl
      simp only [held, hy, ite_false, List.mem_append] at hl ⊢
      rcases hl with hl | hl
      · split at hl <;> simp_all
      · exact .inl ⟨.inr hl, apart l hl⟩
    · have e' : (x == y) = false := by simpa using e
      rw [e'] at k
      simp only [held, hy, ite_false, List.mem_append] at same
      obtain ⟨a, b1⟩ := ih k fun l hn hl => same l hn (.inr hl)
      have mem : b.ref.loc ∈ cells env := by
        simp only [cells, List.mem_map, List.mem_filter]
        exact ⟨(x, b), ⟨mem_of_lookup k, by simpa using hx⟩, rfl⟩
      have ne : b'.ref.loc ≠ b.ref.loc := fun e => hn (e ▸ mem)
      simp only [Ended.set, e', Bool.false_eq_true, ite_false]
      refine ⟨.var hy hp ha ht (by omega) (fun hc => same _ ne (.inl (by simp [hc]))) hn a, ?_⟩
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

/-- A state that says less. -/
theorem Scope.join {a b : Held} (sa : Scope s S a env) (names : a.map (·.1) = b.map (·.1)) :
    Scope s S (join a b) env := by
  induction sa generalizing b with
  | nil => simp at names; subst names; exact .nil
  | mark b' o sc ih => exact .mark b' o (ih names)
  | @var h env y c' b' hy hp ha ht hl hs hn sc ih =>
    cases b with
    | nil => simp at names
    | cons q b =>
      obtain ⟨z, d⟩ := q
      simp only [List.map_cons, List.cons.injEq] at names
      exact .var hy hp ha (fun hc => ht (by simp_all)) hl (fun hc => hs (by simp_all)) hn (ih names.2)

theorem join_comm {a b : Held} (names : a.map (·.1) = b.map (·.1)) : join a b = join b a := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [join]
  | cons p a ih =>
    cases b with
    | nil => simp at names
    | cons q b =>
      simp only [List.map_cons, List.cons.injEq] at names
      simp only [join, List.zipWith_cons_cons] at ih ⊢
      rw [ih names.2, names.1, Bool.and_comm p.2.full, Bool.and_comm p.2.list]

theorem Scope.names (sc : Scope s S h env) : h.map (·.1) = (env.filter (·.1 != "$frame")).map (·.1) := by
  induction sc with
  | nil => rfl
  | mark b _ sc ih => simpa using ih
  | @var h env x c b hx hp ha ht hl hs hn sc ih => simp [hx, ih]

end MojoGrimoire.Soundness.Ended
