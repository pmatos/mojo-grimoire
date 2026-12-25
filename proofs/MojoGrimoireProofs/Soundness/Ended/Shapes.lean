import MojoGrimoireProofs.Soundness.Ended.Variables
import MojoGrimoireProofs.Check.EnvCases

/-!
The forms of the expressions that the check accepts: one with no ends, one with ends around it, or a place with
two layers of ends.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {h h' h'' : Held} {env : Env} {q : Program}

/-- A place that the check knows: a variable, an element of one, or a field. -/
inductive Known : Place → Prop
  | var (x : Name) : Known (.var x)
  | elem (x : Name) (i : Expr) : Known (.index (.var x) i)
  | field (p : Place) (f : Name) : Known (.field p f)

/-- The expressions that the check knows, without their ends. -/
inductive Bare : Expr → Prop
  | int (k : Int) : Bare (.int k)
  | bool (b : Bool) : Bare (.bool b)
  | place {p : Place} : Known p → Bare (.place p)
  | unary {op : UnOp} {a : Expr} : (∀ t, op ≠ .cast t) → Bare (.unary op a)
  | binary {op : BinOp} {a b : Expr} : Bare (.binary op a b)
  | list {u : Ty} {es : List Expr} : Bare (.list (.list u) es)
  | call {f : Name} {args : List Expr} : Bare (.call f args)
  | method {x m : Name} {args : List Expr} : Bare (.method (.var x) m args)

theorem Bare.unmade {e : Expr} (b : Bare e) (y : Place) : e.unmade? y = none := by cases b <;> rfl

/-- An expression that the check may accept. -/
inductive Shape : Expr → Prop
  | bare {a : Expr} : Bare a → Shape a
  | ends {a : Expr} {pre early post : List Place} : Bare a → Shape (.withDrops a pre early post)
  | twice {p : Place} {a b c pre early post : List Place} : Known p →
      Shape (.withDrops (.withDrops (.place p) a b c) pre early post)

theorem cast_none {op : UnOp} {a : Expr} (acc : expr q h (.unary op a) = some h') (t : NumTy) : op ≠ .cast t := by
  intro e; subst e; simp [expr] at acc

theorem bare {e : Expr} (acc : expr q h e = some h') (no : ∀ a pre early post, e ≠ .withDrops a pre early post) : Bare e := by
  have cast := fun op a (is : e = .unary op a) => cast_none (is ▸ acc)
  unfold expr at acc
  split at acc <;> first
    | cases acc; done
    | exact absurd rfl (no _ _ _ _)
    | exact .unary (cast _ _ rfl)
    | exact .place (by constructor)
    | constructor

theorem shape {e : Expr} (acc : expr q h e = some h') : Shape e := by
  by_cases is : ∃ a pre early post, e = .withDrops a pre early post
  · obtain ⟨a, pre, early, post, is⟩ := is
    unfold expr at acc
    split at acc <;> first
      | cases is; done
      | cases acc; done
      | exact .ends (.place (by constructor))
      | exact .twice (by constructor)
      | simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
        obtain ⟨_, acc, -⟩ := acc
        exact .ends (bare acc (by assumption))
      | exact .ends (by constructor)
  · exact .bare (bare acc fun a pre early post e => is ⟨a, pre, early, post, e⟩)

/-- The place `p` names the variable `x`, and `g` holds once its index, if any, is evaluated. -/
inductive Names (q : Program) (h : Held) : Place → Name → Held → Prop
  | var (x : Name) : Names q h (.var x) x h
  | elem {x : Name} {i : Expr} {g : Held} : h.list x = true → expr q h i = some g → Names q h (.index (.var x) i) x g
  | field {p : Place} {f : Name} : h.at (.field p f) = some (.leaf true) → Names q h (.field p f) (root p) h

/-- The variable of a place that the check knows as a struct is one. -/
theorem at_root : ∀ {p : Place} {t : Parts}, h.at p = some t → (h.parts (root p)).isSome
  | .var x, t, k => by rw [Held.at] at k; rw [root, k]; rfl
  | .field p f, t, k => by
    rw [Held.at] at k
    split at k
    · cases k
    · obtain ⟨t', k, -⟩ := Option.bind_eq_some_iff.mp k
      rw [root]; exact at_root (p := p) k
  | .index .., _, k | .transferred _, _, k | .deref .., _, k => by simp [Held.at] at k

theorem full_struct {x : Name} : ∀ {h : Held}, (h.parts x).isSome → h.full x = none
  | [], k => by simp [Held.parts] at k
  | (y, c) :: h, k => by
    rw [parts_cons] at k
    rw [full_cons]
    split at k
    · rename_i e; rw [ite_eq_left e, ite_eq_left k]
    · rename_i e; rw [ite_eq_right e]; exact full_struct k

/-- The place `p` of the variable `x` may be read: `x` holds a value, or `p` is a field of a struct. -/
def Seen (h : Held) (x : Name) (p : Place) : Prop := h.full x = some true ∨ ∃ p' f, p = .field p' f

theorem Names.ready {p : Place} {x : Name} {g : Held} (is : Names q h p x g) (k : Seen g x p) : Ready g x := by
  rcases k with k | ⟨p', f, rfl⟩
  · exact .inl k
  · cases is with | field leaf => exact .inr (at_root (p := .field p' f) leaf)

/-- What the check says of a place that is read. -/
theorem place_acc {p : Place} (acc : expr q h (.place p) = some h') : ∃ x, Names q h p x h' ∧ Seen h' x p := by
  cases bare acc (by simp) with
  | place is =>
  cases is with
  | var x =>
    obtain ⟨rfl, k⟩ := read_some (by simpa only [expr] using acc)
    exact ⟨x, .var x, .inl k⟩
  | field p f =>
    simp only [expr] at acc
    split at acc
    · rename_i leaf
      cases acc
      have leaf : h.at (.field p f) = some (.leaf true) := by simpa using leaf
      exact ⟨_, .field leaf, .inr ⟨p, f, rfl⟩⟩
    · cases acc
  | elem x i =>
    simp only [expr] at acc
    split at acc
    · rename_i list
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
      obtain ⟨g, acc, k⟩ := acc
      obtain ⟨rfl, k⟩ := read_some k
      exact ⟨x, .elem list acc, .inl k⟩
    · cases acc

/-- What the check says of a place that is read with ends around it. -/
theorem place_ends {p : Place} {pre early post : List Place} (acc : expr q h (.withDrops (.place p) pre early post) = some h') :
    ∃ x g g', Names q h p x g ∧ g.full x = some true ∧ drops pre g = some g' ∧ g'.full x = some true ∧
      drops (early ++ post) g' = some h' ∧ ∀ (prog : Program) (env : Env), explicitBuiltinCopy prog env (.withDrops (.place p) pre early post) =
        .withDrops (.place p) pre early post := by
  cases shape acc with
  | bare b => cases b
  | ends b =>
  cases b with
  | place is =>
  cases is with
  | var x =>
    obtain ⟨m, k⟩ := expr_ends acc
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨_, ⟨g, k, k'⟩, k''⟩ := k
    obtain ⟨rfl, f⟩ := read_some k'
    exact ⟨x, h, _, .var x, drops_true k f, k, f, k'', ends_transfer m⟩
  | elem x i =>
    simp only [expr] at acc
    split at acc
    · rename_i list
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
      obtain ⟨_, ⟨g', ⟨_, ⟨g, acc, k⟩, k'⟩, k''⟩, k₃⟩ := acc
      obtain ⟨rfl, k⟩ := read_some k
      obtain ⟨rfl, k''⟩ := read_some k''
      exact ⟨x, _, _, .elem list acc, k, k', k'', k₃, ends_transfer (elem_moved _ _ _ _ _)⟩
    · cases acc
  | field p f => simp [expr] at acc

/-- What the check says of a place with two layers of ends. -/
theorem place_twice {p : Place} {a b c pre early post : List Place} (is : Known p)
    (acc : expr q h (.withDrops (.withDrops (.place p) a b c) pre early post) = some h') :
    ∃ g, (a ≠ [] ∨ b ≠ [] ∨ c ≠ [] ∨ early = [] ∨ post ≠ []) ∧ expr q h (.withDrops (.place p) a b c) = some g ∧ drops (pre ++ early ++ post) g = some h' := by
  cases is with
  | field => simp [expr] at acc
  | _ =>
    rw [expr] at acc
    split at acc
    · cases acc
    · rename_i full
      obtain ⟨g, acc, ds⟩ := Option.bind_eq_some_iff.mp acc
      refine ⟨g, ?_, acc, ds⟩
      rcases a with _ | ⟨_, _⟩ <;> rcases b with _ | ⟨_, _⟩ <;> rcases c with _ | ⟨_, _⟩ <;> rcases early with _ | ⟨_, _⟩ <;>
        rcases post with _ | ⟨_, _⟩ <;> simp_all


end MojoGrimoire.Soundness.Ended
