import MojoGrimoire.Soundness.Statement

/-!
The relation between one checker frame, the interpreter's environment and
the store. It describes the fields of a partially initialized object
separately. A join can leave a slot definitely initialized, definitely
empty, or possibly in either state.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A fully initialized value of a core type. Struct fields have the
declared names in order and each has its declared type. Array values also
have the declared length. -/
inductive ValueAt (prog : Program) : Ty → Value → Prop where
  | int (n : Int) : ValueAt prog .int (.int n)
  | bool (b : Bool) : ValueAt prog .bool (.bool b)
  | none : ValueAt prog .noneType .none
  | list {t vs} (elems : ∀ v ∈ vs, ValueAt prog t v) : ValueAt prog (.list t) (.list vs)
  | array {t n vs} (size : vs.length = n) (elems : ∀ v ∈ vs, ValueAt prog t v) :
      ValueAt prog (.array t n) (.list vs)
  | structVal {s sd fs} (decl : findStruct prog s = some sd)
      (names : fs.map Prod.fst = sd.fields.map Prod.fst)
      (fields : ∀ f t v, (f, t) ∈ sd.fields → (f, v) ∈ fs → ValueAt prog t v) :
      ValueAt prog (.struct s) (.struct s fs)

/-- The contents reached by following a binding and then a field path,
without demanding that the slot has been initialized. -/
def slotAt (m : Machine) (b : Binding) (path : Path) : Option Value := do
  let root ← m.store[b.ref.loc]?
  root.get (b.ref.path ++ path.map Step.field)

/-- Agreement at a live part. A definitely initialized part holds a typed
value. A part with no possible value holds a blank. With conditional
initialization, the concrete execution can take either branch. -/
structure PartAgrees (prog : Program) (v : VarState) (p : Path) (w : Value) : Prop where
  initialized : Check.initialized v.uninit p = true → ValueAt prog (partTy prog v.ty p) w
  empty : Check.initialized v.held p = true → w.empty = true

/-- The state of one frame agrees on the parts that the continuation can
still observe. A live local has a binding of its declared type and an
addressable slot for each such part. Liveness is explicit because ASAP
elaboration can destroy a source variable after its last use. -/
def FrameAgrees (prog : Program) (live : Name → Path → Prop) (s : Check.State)
    (env : Env) (m : Machine) : Prop :=
  ∀ v ∈ s.vars, ∀ p, live v.name p → partTy prog v.ty p ≠ .unknown →
    ∃ b w, env.lookup v.name = some b ∧ b.ty = v.ty ∧ slotAt m b p = some w ∧
      PartAgrees prog v p w

/-- An empty checker frame agrees before the first declaration in main. -/
theorem FrameAgrees.empty (prog : Program) (live : Name → Path → Prop) (s : Check.State)
    (m : Machine) (empty : s.vars = []) : FrameAgrees prog live s [] m := by
  intro v mem
  simp [empty] at mem

/-- The slot of a definitely initialized live part contains a value of
the checker's type for that part. -/
theorem FrameAgrees.read {prog live s env m} (h : FrameAgrees prog live s env m)
    {v p} (mem : v ∈ s.vars) (use : live v.name p)
    (known : partTy prog v.ty p ≠ .unknown) (init : initialized v.uninit p = true) :
    ∃ b w, env.lookup v.name = some b ∧ slotAt m b p = some w ∧
      ValueAt prog (partTy prog v.ty p) w := by
  obtain ⟨b, w, name, _, slot, part⟩ := h v mem p use known
  exact ⟨b, w, name, slot, part.initialized init⟩

end MojoGrimoire.Soundness
