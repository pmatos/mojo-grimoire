import MojoGrimoireProofs.Soundness.StructValue
import MojoGrimoireProofs.Soundness.ValuePath

/-!
Parts of the values in the store: whether two paths overlap, the part at a
path, how a struct changes at some of its parts, and the locations that an
environment names. `Soundness/CallStore.lean` states with them what a call
may overwrite.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A scalar has one type. -/
theorem ScalarValue.unique {t u : Ty} {w : Value} (ht : ScalarValue t w) (hu : ScalarValue u w) :
    t = u := by
  cases ht <;> cases hu <;> rfl

/-- Two references overlap when they are in the same cell and the path of
one is a prefix of the other's, so that a change through one may change
what the other reaches. -/
def Overlaps (a b : Ref) : Prop :=
  a.loc = b.loc ∧ (a.path <+: b.path ∨ b.path <+: a.path)

/-- The part of the store that the reference `r` names. -/
def partAt (store : Array Value) (r : Ref) : Option Value := store[r.loc]?.bind (·.part r.path)

/-- The part at the root of a cell is the cell's contents. -/
theorem partAt_root (store : Array Value) (loc : Nat) : partAt store ⟨loc, []⟩ = store[loc]? := by
  simp only [partAt]
  cases store[loc]? <;> rfl

/-- A part of the store is in one of its cells. -/
theorem partAt_lt {store : Array Value} {r : Ref} {w : Value} (part : partAt store r = some w) :
    r.loc < store.size := by
  simp only [partAt, Option.bind_eq_some_iff] at part
  obtain ⟨c, slot, -⟩ := part
  exact (getElem?_eq_some_iff.mp slot).choose

/-- The reference `r` is in a cell that holds a struct. -/
def StructRoot (store : Array Value) (r : Ref) : Prop := ∃ s fs, store[r.loc]? = some (.struct s fs)

/-- A whole value of a struct type is a struct. -/
theorem WholeValue.structShape {prog : Program} {S : Name} {v : Value} (h : WholeValue prog (.struct S) v) :
    ∃ s fs, v = .struct s fs := by
  cases h with
  | scalar typed => cases typed
  | struct => exact ⟨_, _, rfl⟩

/-- A part at the root of a cell that holds a whole value of a struct
type is in a cell that holds a struct. -/
theorem StructRoot.ofRoot {prog : Program} {store : Array Value} {r : Ref} {S : Name} {w : Value}
    (root : r.path = []) (part : partAt store r = some w) (whole : WholeValue prog (.struct S) w) :
    StructRoot store r := by
  obtain ⟨s, fs, rfl⟩ := whole.structShape
  obtain ⟨loc, path⟩ := r
  subst root
  rw [partAt_root] at part
  exact ⟨s, fs, part⟩

/-- A struct cell may change only at the given references. Every whole
part keeps its type. For structs this uses the distinct field names of
an accepted program. The rest of the cell may be partly initialized. -/
structure StructChange (fields : List Ref) (i : Nat) (old new : Option Value) : Prop where
  roots : ∃ s fs gs, old = some (.struct s fs) ∧ new = some (.struct s gs)
  kept : ∀ path, (∀ r ∈ fields, ¬ Overlaps r ⟨i, path⟩) →
    new.bind (·.part path) = old.bind (·.part path)
  typed : ∀ path v, old.bind (·.part path) = some v →
    ∀ prog t, WholeValue prog t v → (∀ s, t = .struct s → checkProgram prog = .ok ()) →
    ∃ w, new.bind (·.part path) = some w ∧ WholeValue prog t w

namespace StructChange

variable {fields : List Ref} {i : Nat} {a b c : Option Value}

/-- Keeping a struct is a permissible update at any set of paths. -/
theorem same {s fs} (slot : a = some (.struct s fs)) (eq : b = a) : StructChange fields i a b :=
  ⟨⟨s, fs, fs, slot, eq.trans slot⟩, fun _ _ => by rw [eq],
    fun _ v get _ _ whole _ => ⟨v, by rw [eq, get], whole⟩⟩

/-- A cell disjoint from all permitted writes is unchanged. -/
theorem unchanged (h : StructChange fields i a b) (away : ∀ r ∈ fields, r.loc ≠ i) : b = a := by
  obtain ⟨s, fs, gs, old, new⟩ := h.roots
  rw [old, new]
  simpa only [old, new, Option.bind_some, Value.part] using h.kept [] (fun r mem overlap => away r mem overlap.1)

/-- Sequential writes preserve all the same typed and disjoint parts. -/
theorem trans (h : StructChange fields i a b) (next : StructChange fields i b c) :
    StructChange fields i a c := by
  obtain ⟨s, fs, gs, old, mid⟩ := h.roots
  obtain ⟨_, _, hs, mid', now⟩ := next.roots
  cases mid.symm.trans mid'
  refine ⟨⟨s, fs, hs, old, now⟩, fun p away => (next.kept p away).trans (h.kept p away), ?_⟩
  intro path v get prog t whole valid
  obtain ⟨w, part, typed⟩ := h.typed path v get prog t whole valid
  exact next.typed path w part prog t typed valid

end StructChange

/-- Is `e` the mark that a body puts between its parameters and its locals
(`frameMark`)? It is not owned, and its type is `None`, which no variable
of the fragments has. A reference of the same name is bound with `ref`. -/
def isMark (e : Name × Binding) : Bool :=
  e.1 == frameMark.1 && !e.2.owned && !e.2.alias && e.2.ty matches .noneType

/-- The bindings of `env` that name a variable: all but the marks. -/
def named (env : Env) : Env := env.filter (!isMark ·)

/-- The mark names no variable. -/
@[simp] theorem named_mark (env : Env) : named (frameMark :: env) = named env := rfl

/-- The empty environment names nothing. -/
@[simp] theorem named_nil : named [] = [] := rfl

/-- The variables of two parts of an environment are the variables of each. -/
@[simp] theorem named_append (new env : Env) : named (new ++ env) = named new ++ named env :=
  List.filter_append ..

/-- A binding that is no mark names a variable. -/
theorem named_cons {e : Name × Binding} (plain : isMark e = false) (env : Env) :
    named (e :: env) = e :: named env := by
  simp [named, plain]

/-- A variable of an extended environment is the new one or an old one. -/
theorem mem_named_cons {e b : Name × Binding} {env : Env} (mem : e ∈ named (b :: env)) :
    e = b ∨ e ∈ named env := by
  obtain ⟨mem, plain⟩ := List.mem_filter.mp mem
  exact (List.mem_cons.mp mem).imp_right fun mem => List.mem_filter.mpr ⟨mem, plain⟩

/-- A binding of a type that is not `None` is no mark. -/
theorem isMark_ty {e : Name × Binding} (ty : e.2.ty ≠ .noneType) : isMark e = false := by
  unfold isMark
  split
  · rename_i eq; exact absurd eq ty
  · simp

/-- A binding with a name of its own is no mark. -/
theorem isMark_name {e : Name × Binding} (name : e.1 ≠ frameMark.1) : isMark e = false := by
  simp [isMark, name]

/-- Without marks every binding names a variable. -/
theorem named_eq {env : Env} (plain : ∀ e ∈ env, isMark e = false) : named env = env :=
  List.filter_eq_self.mpr fun e mem => by simp [plain e mem]

/-- A reference bound with `ref` is no mark. -/
theorem isMark_alias {e : Name × Binding} (alias : e.2.alias = true) : isMark e = false := by
  simp [isMark, alias]

/-- Each variable is one of the bindings. -/
theorem mem_of_named {env : Env} {e : Name × Binding} (mem : e ∈ named env) : e ∈ env :=
  (List.mem_filter.mp mem).1

/-- A binding that is no mark is a variable of its environment. -/
theorem mem_named {env : Env} {e : Name × Binding} (mem : e ∈ env) (plain : isMark e = false) :
    e ∈ named env :=
  List.mem_filter.mpr ⟨mem, by simp [plain]⟩

/-- A binding that names no variable is a mark, which is not owned. -/
theorem owned_of_unnamed {env : Env} {e : Name × Binding} (mem : e ∈ env) (out : e ∉ named env) :
    e.2.owned = false := by
  cases mark : isMark e with
  | false => exact absurd (mem_named mem mark) out
  | true =>
    simp only [isMark, Bool.and_eq_true, Bool.not_eq_true'] at mark
    exact mark.1.1.2

end MojoGrimoire.Soundness
