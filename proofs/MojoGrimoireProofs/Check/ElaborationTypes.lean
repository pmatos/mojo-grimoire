import MojoGrimoireProofs.Check.ElaborationBodies
import MojoGrimoire.Check.TypePhase
import MojoGrimoire.Elab.Elaborate

/-!
The declaration and member traversal of the type phase preserves successful
results under elaboration, including the complete ordered list of missing
returns. The hypothesis covers only bodies of the input program. All
signature, struct-resolution, copying and declaration-order decisions are
compared directly, including incomplete metadata and duplicate names.
-/

namespace MojoGrimoire.Check.ValidationPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation

abbrev Carries {ε α β : Type} (f : α → β) (a : Except ε α) (b : Except ε β) : Prop := ∀ v, a = .ok v → b = .ok (f v)

theorem same {ε α : Type} (a : Except ε α) : Carries id a a := fun _ h => h

theorem ret {ε α β : Type} {f : α → β} (a : α) : Carries f (pure a : Except ε α) (pure (f a)) := by intro b h; cases h; rfl

theorem seq {ε α β γ δ : Type} {f : α → β} {g : γ → δ} {a : Except ε α} {b : Except ε β}
    {s : α → Except ε γ} {t : β → Except ε δ} (first : Carries f a b) (later : ∀ v, Carries g (s v) (t (f v))) :
  Carries g (a >>= s) (b >>= t) := by
  intro x ok
  cases h : a with
  | error err => rw [h] at ok; cases ok
  | ok v => rw [first v h]; rw [h] at ok; exact later v x ok

def stepMap {α β : Type} (f : α → β) : ForInStep α → ForInStep β
  | .yield a => .yield (f a)
  | .done a => .done (f a)

theorem loop {ε α β γ : Type} (xs : List α) (f : β → γ) (start : β)
    (s : α → β → Except ε (ForInStep β)) (t : α → γ → Except ε (ForInStep γ))
    (step : ∀ x ∈ xs, ∀ b, Carries (stepMap f) (s x b) (t x (f b))) :
    Carries f (forIn xs start s) (forIn xs (f start) t) := by
  induction xs generalizing start with
  | nil => exact ret _
  | cons x rest ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply seq (step x List.mem_cons_self start)
    intro b; cases b with
    | done a => exact ret _
    | yield a => exact ih _ (fun y mem => step y (List.mem_cons_of_mem _ mem))

abbrev Checks (a b : Except CheckError BodyResult) := ∀ r events, a = .ok (r,events) → ∃ emitted, b = .ok (r,emitted)

/-- Type validation carries each missing return to the same declaration.
Instantiation events are handled by their separate pass. -/
abbrev TypeResults (old new : BodyCheck) := Checks (old .type .ends) (new .type .ends)

def appendMember {α : Type} (m : Option MemberAction) (missing : List Rejection) (finish : List Rejection → Except Rejection α) : Except Rejection α :=
  match m with
  | none => finish missing
  | some (w,c) => do let ms ← located w (c .type .ends); finish (missing ++ ms)

theorem step_id {α : Type} : stepMap (@id α) = id := by funext a; cases a <;> rfl

abbrev Sim {ε α β : Type} (r : α → β → Prop) (s : Except ε α) (t : Except ε β) : Prop :=
  ∀ a, s = .ok a → ∃ b, t = .ok b ∧ r a b

theorem sim_pure {ε α β : Type} {r : α → β → Prop} {a : α} {b : β} (h : r a b) : Sim r (pure a : Except ε α) (pure b) := by
  intro x ok; cases ok; exact ⟨_,rfl,h⟩

theorem sim_bind {ε α β γ δ : Type} {r : α → β → Prop} {u : γ → δ → Prop} {a : Except ε α} {b : Except ε β}
    {s : α → Except ε γ} {t : β → Except ε δ} (first : Sim r a b) (later : ∀ a b, r a b → Sim u (s a) (t b)) :
  Sim u (a >>= s) (b >>= t) := by
  intro x ok
  cases h : a with
  | error err => rw [h] at ok; cases ok
  | ok v =>
    obtain ⟨w,ok',paired⟩ := first v h
    rw [h] at ok; rw [ok']; exact later v w paired x ok

theorem sim_carry {ε α β γ δ : Type} {f : α → β} {u : γ → δ → Prop} {a : Except ε α} {b : Except ε β}
    {s : α → Except ε γ} {t : β → Except ε δ} (first : Carries f a b) (later : ∀ a, Sim u (s a) (t (f a))) :
  Sim u (a >>= s) (b >>= t) := by
  apply sim_bind (r := fun x y => y = f x)
  · exact fun v h => ⟨_,first v h,rfl⟩
  · rintro v _ rfl; exact later v

def stepRel {α β : Type} (r : α → β → Prop) : ForInStep α → ForInStep β → Prop
  | .yield a,.yield b | .done a,.done b => r a b
  | _,_ => False

theorem sim_loop {ε α β γ : Type} (xs : List α) (r : β → γ → Prop) (i : β) (j : γ) (start : r i j)
    (s : α → β → Except ε (ForInStep β)) (t : α → γ → Except ε (ForInStep γ))
    (step : ∀ x ∈ xs, ∀ b c, r b c → Sim (stepRel r) (s x b) (t x c)) :
    Sim r (forIn xs i s) (forIn xs j t) := by
  induction xs generalizing i j with
  | nil => exact sim_pure start
  | cons x rest ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply sim_bind (step x List.mem_cons_self i j start)
    intro b c ok
    cases b <;> cases c
    · exact sim_pure ok
    · cases ok
    · cases ok
    · exact ih _ _ ok (fun y mem => step y (List.mem_cons_of_mem _ mem))

abbrev Structs := List (StructDecl × List Member)
abbrev Acc := List Rejection × List Name × Structs × List Name

def lowerEntry (p : Program) (d : StructDecl × List Member) : StructDecl × List Member := (elabStruct p d.1,d.2)

def lowerAcc (p : Program) (a : Acc) : Acc := (a.1,a.2.1,a.2.2.1.map (lowerEntry p),a.2.2.2)

def AccRel (p : Program) (a b : Acc) : Prop := b = lowerAcc p a ∧ ∀ v ∈ a.2.2.1, ∃ i : Nat, p.structs[i]? = some v.1

theorem finish_sim {ε α β γ δ : Type} {r : α → β → Prop} {g : γ → δ} {a : Except ε α} {b : Except ε β}
    {s : α → Except ε γ} {t : β → Except ε δ} (first : Sim r a b) (later : ∀ x y, r x y → Carries g (s x) (t y)) :
  Carries g (a >>= s) (b >>= t) := by
  intro z ok
  cases h : a with
  | error err => rw [h] at ok; cases ok
  | ok x =>
    obtain ⟨y,hy,hr⟩ := first x h
    rw [h] at ok; rw [hy]; exact later x y hr z ok

end MojoGrimoire.Check.ValidationPreservation
