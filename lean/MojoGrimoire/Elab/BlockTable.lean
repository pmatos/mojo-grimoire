import MojoGrimoire.Elab.Counted

/-!
Persistent first bindings. A declaration replaces just the path of its
UTF-8 bytes. Siblings have distinct bytes, so their number is bounded
even when all names start with different Unicode characters. Count the
bytes and the edges examined on descent and on return.

A table may travel with a scope whose lists are later replaced. Use it
only for the very list it describes, and extend it only for a new head
on that list. The four concrete equality tests use the same shortcut
for shared lists as the tables of program declarations.
-/

namespace MojoGrimoire.Elab.BlockTable

open MojoGrimoire.Core

inductive Trie (α : Type) where
  | node (answer : Option α) (edges : List (UInt8 × Trie α))

variable {α : Type}

namespace Trie

def child (c : UInt8) : List (UInt8 × Trie α) → Counted (Trie α)
  | [] => ⟨.node none [], 0⟩
  | (d, t) :: more =>
    if c = d then ⟨t, 1⟩ else
      let tail := child c more
      ⟨tail.value, tail.work + 1⟩

def replace (c : UInt8) (t : Trie α) :
    List (UInt8 × Trie α) → Counted (List (UInt8 × Trie α))
  | [] => ⟨[(c, t)], 0⟩
  | (d, u) :: more =>
    if c = d then ⟨(c, t) :: more, 1⟩ else
      let tail := replace c t more
      ⟨(d, u) :: tail.value, tail.work + 1⟩

theorem child_replace (c d : UInt8) (t : Trie α) (edges : List (UInt8 × Trie α)) :
    (child d (replace c t edges).value).value = if d = c then t else (child d edges).value := by
  induction edges with
  | nil => simp only [replace, child]; grind
  | cons pair more ih =>
    obtain ⟨k, u⟩ := pair
    simp only [replace]
    split <;> simp only [child] <;> grind

def get (t : Trie α) : List UInt8 → Counted (Option α)
  | [] => match t with | .node a _ => ⟨a, 1⟩
  | c :: cs =>
    let .node _ edges := t
    let next := child c edges
    let hit := next.value.get cs
    ⟨hit.value, next.work + hit.work + 1⟩

def put (t : Trie α) (a : α) : List UInt8 → Counted (Trie α)
  | [] => match t with | .node _ edges => ⟨.node (some a) edges, 1⟩
  | c :: cs =>
    let .node old edges := t
    let next := child c edges
    let branch := next.value.put a cs
    let updated := replace c branch.value edges
    ⟨.node old updated.value, next.work + branch.work + updated.work + 1⟩

theorem get_put (t : Trie α) (a : α) (key query : List UInt8) :
    ((t.put a key).value.get query).value =
      if query = key then some a else (t.get query).value := by
  induction key generalizing t query with
  | nil => cases t <;> cases query <;> simp [put, get]
  | cons c cs ih =>
    cases t with
    | node e edges =>
      cases query with
      | nil => rfl
      | cons d ds =>
        simp only [put, get, child_replace, List.cons.injEq]
        by_cases h : d = c
        · subst d; simp [ih]
        · simp [h]

theorem get_empty (key : List UInt8) :
    (get (.node none [] : Trie α) key).value = none := by
  induction key <;> simp_all [get, child]

end Trie

abbrev Entries (α : Type) := List (Name × α)

def key (x : Name) := x.toByteArray.data.toList

def build : Entries α → Counted (Trie α)
  | [] => ⟨.node none [], 0⟩
  | (x, a) :: rest =>
    let t := build rest
    let next := t.value.put a (key x)
    ⟨next.value, t.work + next.work + 1⟩

theorem build_eq (xs : Entries α) (x : Name) :
    ((build xs).value.get (key x)).value = xs.lookup x := by
  induction xs with
  | nil => exact Trie.get_empty _
  | cons pair rest ih =>
    obtain ⟨y, a⟩ := pair
    have same : key x = key y ↔ x = y :=
      ⟨fun h => String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h)), congrArg key⟩
    simp only [build, Trie.get_put, same, List.lookup_cons, ih]
    by_cases h : x = y
    · simp [h]
    · have ne : (x == y) = false := by simpa using h
      simp only [ne, h, ite_false]

/-- Keep the source list alongside its index. -/
structure Table (α : Type) where
  entries : Entries α
  root : Trie α
  correct : root = (build entries).value

def fresh (xs : Entries α) : Counted (Table α) :=
  let b := build xs
  ⟨⟨xs, b.value, rfl⟩, b.work⟩

def extend (t : Table α) (x : Name) (a : α) : Counted (Table α) :=
  let next := t.root.put a (key x)
  ⟨⟨(x, a) :: t.entries, next.value, by simp only [next, t.correct, build]⟩, next.work + 1⟩

/-- An unchanged scope shares its table. Adding a binding shares the
unaffected subtrees. A rewrite of the entries starts a new table. -/
def sync (same : DecidableEq (Entries α)) (old : Option (Table α)) (xs : Entries α) :
    Counted (Table α) :=
  match old with
  | none => fresh xs
  | some t =>
    if @decide _ (same t.entries xs) then ⟨t, 1⟩ else
    match xs with
    | [] => fresh []
    | (x,a) :: rest =>
      if @decide _ (same t.entries rest) then extend t x a else fresh xs

theorem sync_entries (same : DecidableEq (Entries α)) (old : Option (Table α)) (xs : Entries α) :
    (sync same old xs).value.entries = xs := by
  cases old with
  | none => rfl
  | some t =>
    simp only [sync, decide_eq_true_eq]
    split
    · assumption
    · cases xs with
      | nil => rfl
      | cons pair rest =>
        obtain ⟨x, a⟩ := pair
        by_cases h : t.entries = rest <;> simp [h, extend, fresh]

/-- Retain the actual new list, including its head cell. Reconstructing
an equal list on extension would make each subsequent validity check
compare the two lists structurally. -/
def refresh (same : DecidableEq (Entries α)) (old : Option (Table α)) (xs : Entries α) :
    Counted (Table α) :=
  let step := sync same old xs
  ⟨⟨xs, step.value.root, by rw [step.value.correct, sync_entries]⟩, step.work⟩

/-- A missing or stale table cannot change the result of a lookup. -/
def find (same : DecidableEq (Entries α)) (xs : Entries α) (x : Name) :
    Option (Table α) → Option α
  | none => xs.lookup x
  | some t =>
    if @decide _ (same t.entries xs) then (t.root.get (key x)).value else xs.lookup x

theorem find_eq (same : DecidableEq (Entries α)) (xs : Entries α) (x : Name) (t : Option (Table α)) :
    find same xs x t = xs.lookup x := by
  cases t with
  | none => rfl
  | some t =>
    simp only [find, decide_eq_true_eq, t.correct, build_eq]
    split
    · next h => rw [h]
    · rfl

abbrev Cache (α : Type) := Squash (Option (Table α))

def update (same : DecidableEq (Entries α)) (cache : Cache α) (xs : Entries α) : Cache α :=
  Quot.lift (fun
    | none => Squash.mk none
    | some t => Squash.mk (some (refresh same (some t) xs).value))
    (fun _ _ _ => Subsingleton.elim _ _) cache

def lookup (same : DecidableEq (Entries α)) (cache : Cache α) (xs : Entries α) (x : Name) : Option α :=
  Quot.lift (find same xs x)
    (fun a b _ => (find_eq same xs x a).trans (find_eq same xs x b).symm) cache

theorem lookup_eq (same : DecidableEq (Entries α)) (cache : Cache α) (xs : Entries α) (x : Name) :
    lookup same cache xs x = xs.lookup x := by
  rcases cache with ⟨t⟩
  exact find_eq same xs x t

def seed (xs : Entries α) : Cache α := Squash.mk (some (fresh xs).value)

def read (_same : DecidableEq (Entries α)) (_cache : Cache α) (xs : Entries α) (x : Name) : Option α :=
  xs.lookup x

@[csimp] theorem read_eq_lookup : @read = @lookup := by
  funext α same cache xs x
  exact (lookup_eq same cache xs x).symm

end MojoGrimoire.Elab.BlockTable
