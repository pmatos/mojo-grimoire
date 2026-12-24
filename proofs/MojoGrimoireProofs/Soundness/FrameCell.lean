import MojoGrimoireProofs.Soundness.ScalarOperand
import MojoGrimoireProofs.Soundness.ListValue
import MojoGrimoireProofs.Soundness.StructValue
import MojoGrimoireProofs.Soundness.RefScope

/-!
The cells of the variables of a frame, one at a time. A variable that is
no reference is bound at a part of a cell, owned when the function owns
it: the root of the cell for a scalar or a list variable, which holds a
blank or a complete value of its type, and any part of a cell that holds
a struct for a read-only or mutable borrow of a whole value. A reference bound with `ref` has a binding the function does not
own, which writes through. Two variables of different names that are no
references are apart when their cells overlap only if both are `read`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Check.TypeCleanup

/-- An owned scalar binding allocated at the root of a fresh store cell. -/
def scalarBinding (loc : Nat) (t : Ty) (conv : Option Conv := none) : Binding :=
  ⟨⟨loc, []⟩, true, t, false, conv⟩

/-- The binding of the scalar variable `v` at the root of the cell `loc`:
owned when the function owns `v`. -/
def varBinding (loc : Nat) (v : VarState) (conv : Option Conv := none) : Binding :=
  ⟨⟨loc, []⟩, v.access == .owned, v.ty, false, conv⟩

/-- The binding of the variable `v` at the part `r` of a cell: owned when
the function owns `v`. A parameter keeps its convention `conv`. At the root of a cell it is `v`'s binding there. -/
def partBinding (r : Ref) (v : VarState) (conv : Option Conv := none) : Binding :=
  ⟨r, v.access == .owned, v.ty, false, conv⟩

/-- A scalar variable that the function does not own has a binding it
does not own. -/
theorem ScalarAccess.free {a : Access} (h : ScalarAccess a) (ne : a ≠ .owned) : (a == .owned) = false := by
  rcases h with rfl | rfl | rfl
  · exact absurd rfl ne
  · rfl
  · rfl

/-- An owned variable has an owned binding. -/
theorem varBinding_owned {loc : Nat} {v : VarState} {conv : Option Conv} (owned : v.access = .owned) :
    varBinding loc v conv = scalarBinding loc v.ty conv := by
  simp only [varBinding, scalarBinding, owned]
  rfl

/-- The cell of a variable of the fragment, a scalar or a list of
scalars, is blank or complete. Definite initialization and definite
emptiness each restrict the choice made by the current path. The cell of a
parameter that the function does not own always holds a complete value. -/
structure ScalarCell (v : VarState) (w : Value) : Prop where
  access : ScalarAccess v.access
  ty : LocalTy v.ty
  fits : w = .uninit ∨ LocalValue v.ty w
  full : initialized v.uninit [] = true → LocalValue v.ty w
  empty : initialized v.held [] = true → w = .uninit
  borrowed : v.access ≠ .owned → LocalValue v.ty w

/-- A complete scalar or list occupies a cell of its type when the
variable is not definitely empty. -/
theorem ScalarCell.filled {v : VarState} {w} (access : ScalarAccess v.access)
    (typed : LocalValue v.ty w) (held : initialized v.held [] = false) : ScalarCell v w :=
  ⟨access, typed.ty, .inr typed, fun _ => typed, by simp [held], fun _ => typed⟩

/-- A value type of a local is a scalar. -/
theorem ValueTy.local {t : Ty} (value : ValueTy t) (ty : LocalTy t) : t = .int ∨ t = .bool := by
  rcases ty with h | ⟨u, rfl, -⟩
  · exact h
  · rcases value with h | h | h <;> cases h

/-- A variable that the environment finds is one of its bindings. -/
theorem lookup_mem {env : Env} {x : Name} {b : Binding} (found : env.lookup x = some b) :
    (x, b) ∈ env := by
  obtain ⟨pre, post, eq, _⟩ := List.lookup_eq_some_iff.mp found
  simp [eq]

/-- In an environment whose names are distinct, each binding is the one
its name finds. -/
theorem lookup_of_mem {env : Env} (distinct : (env.map Prod.fst).Nodup) {e : Name × Binding}
    (mem : e ∈ env) : env.lookup e.1 = some e.2 := by
  induction env with
  | nil => simp at mem
  | cons h t ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [List.lookup]
    · have ne : e.1 ≠ h.1 := fun eq => distinct.1 (eq ▸ List.mem_map_of_mem mem)
      simp [List.lookup, beq_eq_false_iff_ne.mpr ne, ih distinct.2 mem]

/-- A name that no binding of `new` has is found past them. -/
theorem lookup_append_out {new env : Env} {x : Name} (out : x ∉ new.map Prod.fst) :
    (new ++ env).lookup x = env.lookup x := by
  induction new with
  | nil => rfl
  | cons h t ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at out
    simp [List.lookup, beq_eq_false_iff_ne.mpr out.1, ih out.2]

/-- The cells of two variables of `vars` of different names that are no
references, as `env` binds them, overlap only when both are `read`
parameters, which the function never changes. -/
def CellsApart (vars : List VarState) (env : Env) : Prop :=
  ∀ v ∈ vars, ∀ w ∈ vars, v.name ≠ w.name → ∀ a b, env.lookup v.name = some a → env.lookup w.name = some b →
    a.alias = false → b.alias = false → Overlaps a.ref b.ref → v.access = .readOnly ∧ w.access = .readOnly

/-- A variable of the second of two aligned lists has one of the same
name, type and access in the first. -/
theorem Aligned.mem {vars other : List VarState} (same : Aligned vars other) {u : VarState} (mem : u ∈ other) :
    ∃ u' ∈ vars, u'.name = u.name ∧ u'.ty = u.ty ∧ u'.access = u.access := by
  have key : bindingKey u ∈ vars.map bindingKey := same ▸ List.mem_map_of_mem mem
  obtain ⟨u', hu', eq⟩ := List.mem_map.mp key
  simp only [bindingKey, Prod.mk.injEq] at eq
  exact ⟨u', hu', eq.1, eq.2.1, eq.2.2⟩

/-- Overlap depends only on the names and the access of the variables. -/
theorem CellsApart.aligned {vars other : List VarState} {env : Env} (apart : CellsApart vars env)
    (same : Aligned vars other) : CellsApart other env := by
  intro v hv w hw ne a b seenA seenB pa pb over
  obtain ⟨v', hv', nv, -, av⟩ := Aligned.mem same hv
  obtain ⟨w', hw', nw, -, aw⟩ := Aligned.mem same hw
  rw [← nv] at seenA ne
  rw [← nw] at seenB ne
  rw [← av, ← aw]
  exact apart v' hv' w' hw' ne a b seenA seenB pa pb over

/-- The binding of a reference bound with `ref`: the function does not own
it, and it writes through to its referent. -/
def RefBinding (v : VarState) (b : Binding) : Prop :=
  (∃ os ss m tmp, v.access = .alias os ss m tmp) ∧ b.owned = false ∧ b.alias = true

/-- A borrowed part of a struct cell. Read-only parameters name whole
structs. A mutable parameter may also name a scalar field. -/
structure BorrowCell (parts : Bool) (prog : Program) (v : VarState) (w : Value) : Prop where
  kind : (v.access = .readOnly ∧ ∃ S, v.ty = .struct S) ∨ parts = true ∧ v.access = .mutable
  whole : WholeValue prog v.ty w

/-- A borrow of a part never owns the containing cell. -/
theorem BorrowCell.free {parts prog v w} (cell : BorrowCell parts prog v w) : v.access ≠ .owned := by
  rcases cell.kind with ⟨read, _⟩ | ⟨_, writable⟩ <;> simp [*]

/-- A cell that holds a scalar fits a variable whose cell it held one of
the same type. -/
theorem ScalarCell.overwrite {v : VarState} {t : Ty} {w w' : Value} (cell : ScalarCell v w)
    (old : ScalarValue t w) (new : ScalarValue t w') : ScalarCell v w' := by
  have ty : v.ty = t := by
    rcases cell.fits with rfl | typed
    · cases old
    · exact typed.scalarTy old
  have typed : ScalarValue v.ty w' := by rw [ty]; exact new
  refine .filled cell.access (.scalar typed) (Bool.eq_false_iff.mpr fun held => ?_)
  have blank := cell.empty held
  subst blank
  cases old

/-- The cell of a scalar or a list variable holds no struct. -/
theorem ScalarCell.notStruct {v : VarState} {w : Value} (cell : ScalarCell v w) (s : Name)
    (fs : List (Name × Value)) : w ≠ .struct s fs := by
  intro eq
  rcases cell.fits with h | h
  · rw [eq] at h
    cases h
  · generalize v.ty = t at h
    rw [eq] at h
    cases h with
    | scalar typed => cases typed

/-- A name that a new binding does not have is looked up past it. -/
theorem lookup_cons_ne {env : Env} {x y : Name} {b : Binding} (ne : y ≠ x) :
    ((x, b) :: env).lookup y = env.lookup y := by
  simp [List.lookup, beq_eq_false_iff_ne.mpr ne]

end MojoGrimoire.Soundness
