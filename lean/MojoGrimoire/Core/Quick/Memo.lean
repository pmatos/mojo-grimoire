import Std.Data.HashMap

/-!
Answers that a run finds once and looks up after that. The answers are a list,
each found when it is first asked for, and a hash table of the list finds one
without a search. The table changes no meaning: it says what the list says, and
all tables of one list are equal. The theorem lets the compiled code use it.
-/

namespace MojoGrimoire.Core

variable {κ α : Type} [BEq κ] [Hashable κ]

/-- A hash table of the answers `entries`, made when it is first used. -/
structure MemoTable (entries : List (κ × Thunk α)) where
  at_ : Thunk (Std.HashMap κ (Thunk α))
  at_eq (k : κ) : at_.get[k]? = entries.lookup k

/-- Answers by their keys, with a hash table of them or without. -/
structure Memo (κ α : Type) [BEq κ] [Hashable κ] where
  entries : List (κ × Thunk α) := []
  table : Squash (Option (MemoTable entries)) := Squash.mk none

/-- The answer for the key `k`, if there is one. -/
def Memo.find? (memo : Memo κ α) (k : κ) : Option α := (memo.entries.lookup k).map Thunk.get

/-- The hash table of the answers `entries`, the first of each key. -/
def hashEntries : List (κ × Thunk α) → Std.HashMap κ (Thunk α)
  | [] => ∅
  | (k, a) :: entries => (hashEntries entries).insert k a

theorem hashEntries_eq [LawfulBEq κ] [LawfulHashable κ] (entries : List (κ × Thunk α)) (k : κ) :
    (hashEntries entries)[k]? = entries.lookup k := by
  induction entries with
  | nil => simp [hashEntries]
  | cons e entries ih =>
    obtain ⟨own, a⟩ := e
    rw [hashEntries, Std.HashMap.getElem?_insert, ih, List.lookup_cons]
    by_cases same : own = k
    · subst same
      simp
    · have other : (k == own) = false := by simpa using Ne.symm same
      simp [same, other]

/-- The answers with a hash table. -/
def Memo.tabled [LawfulBEq κ] [LawfulHashable κ] (memo : Memo κ α) : Memo κ α :=
  { memo with table := Squash.mk (some ⟨.mk fun _ => hashEntries memo.entries, hashEntries_eq _⟩) }

/-- The table changes no meaning. -/
@[simp] theorem Memo.tabled_eq [LawfulBEq κ] [LawfulHashable κ] (memo : Memo κ α) : memo.tabled = memo := by
  unfold Memo.tabled
  congr 1
  exact Subsingleton.elim _ _

/-- `Memo.find?`, by the table if there is one. -/
def Memo.quickFind? (memo : Memo κ α) (k : κ) : Option α :=
  Quot.lift (fun
    | none => (memo.entries.lookup k).map Thunk.get
    | some table => (table.at_.get[k]?).map Thunk.get)
    (fun a b _ => by cases a <;> cases b <;> simp [MemoTable.at_eq]) memo.table

@[csimp] theorem Memo.find?_eq_quick : @Memo.find? = @Memo.quickFind? := by
  funext κ α _ _ memo k
  rcases memo with ⟨entries, ⟨table⟩⟩
  cases table <;> simp [Memo.find?, Memo.quickFind?, MemoTable.at_eq]

/-- What `g` gives for each of `xs`, under its `key`. -/
def Memo.of {β : Type} (key : β → κ) (g : β → α) (xs : List β) : Memo κ α where
  entries := xs.map fun x => (key x, .mk fun _ => g x)

theorem Memo.of_find? [LawfulBEq κ] {β : Type} (key : β → κ) (g : β → α) (xs : List β) (k : κ) :
    ∀ a ∈ (Memo.of key g xs).find? k, ∃ x, key x = k ∧ a = g x := by
  induction xs with
  | nil => simp [Memo.of, Memo.find?]
  | cons x xs ih =>
    simp only [Memo.of, Memo.find?, List.map_cons, List.lookup_cons]
    cases same : k == key x with
    | true =>
      simp only [Option.map_some, Option.mem_def, Option.some.injEq]
      rintro a rfl
      exact ⟨x, (eq_of_beq same).symm, rfl⟩
    | false => exact ih

/-- Whether two answers not yet asked for are equal. -/
instance [DecidableEq α] : DecidableEq (Thunk α) := fun ⟨f⟩ ⟨g⟩ =>
  if h : f () = g () then isTrue (congrArg Thunk.mk (funext fun _ => h))
  else isFalse fun e => h (congrArg (fun t : Thunk α => t.fn ()) e)

/-- Whether two tables of answers are equal. -/
instance [DecidableEq κ] [DecidableEq α] : DecidableEq (Memo κ α) := fun
  | ⟨xs, s⟩, ⟨ys, t⟩ =>
    if h : xs = ys then isTrue (by subst h; congr 1; exact Subsingleton.elim _ _)
    else isFalse fun e => h (congrArg Memo.entries e)

end MojoGrimoire.Core
