import MojoGrimoire.Check.ElementRead
import MojoGrimoire.Soundness.ScalarArgCheck

/-!
Checking a read of an element `xs[i]` of a list variable, in the type and
flow phases with not every check on. The index is checked as an argument
of type `Int`, and the list must be initialized where the checker
validates ownership. A negative constant index is
rejected only once the functions are instantiated, so a proof about the
type and flow phases does not use it: an index out of bounds, negative or
not, ends a run with an error that soundness permits. The facts here take
what checking the index gives, whatever the expressions of the fragment.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Checking an index reads the state when its check reads the state in
which indices are checked. -/
theorem inIndexReads {α : Type} {x : CheckM α} {s : Check.State} {P : α → Prop}
    (h : CheckReads x (TypeCleanup.indexStateOf s) P) : CheckReads (inIndex x) s P := by
  intro c a s' ok
  obtain ⟨mid, run, rfl⟩ := inIndex_ok ok
  obtain ⟨eq, post⟩ := h c a mid run
  refine ⟨?_, post⟩
  rw [eq]
  rfl

/-- Checking an index of a list that is no literal or string reads the
state, and gives what its check gives of an `Int`. -/
theorem listIndexReads {prog : Program} {s : Check.State} {i : Expr} {Q : Ty → Prop} (u : Ty)
    (list : ∀ t es, i ≠ .list t es) (str : ∀ t, i ≠ .str t)
    (value : ∀ ref, CheckReads (checkExprAs prog ref i) (TypeCleanup.indexStateOf s) Q) :
    CheckReads (checkIndex prog (some (.list u)) i) s (fun _ => Q .int) := by
  by_cases place : ∃ p, i = .place p
  · obtain ⟨p, rfl⟩ := place
    rw [checkIndex_place]
    apply inIndexReads
    apply CheckReads.copyLast
    apply CheckReads.bind (value true)
    intro t typed
    apply CheckReads.bind (ScalarCheck.expectSame _ .int t)
    rintro _ rfl
    exact CheckReads.bind (ScalarCheck.markReads _) fun _ _ => CheckReads.pure _ typed
  · rw [checkIndex_value prog u (fun p eq => place ⟨p, eq⟩) list str]
    exact inIndexReads (ScalarCheck.resultCopyRetry _ .int (checkExprAs prog · i) _ (value false))

/-- A variable held as a local or a parameter of the fragment is no
reference bound with `ref`. -/
theorem ScalarAccess.notAlias {a : Access} (h : ScalarAccess a) : ∀ os m o t, a ≠ .alias os m o t := by
  rcases h with rfl | rfl | rfl <;> intros <;> simp

/-- Checking the indices of an element of a list variable reads the state,
and gives what checking the index gives of an `Int`. -/
theorem elemIndicesReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty} {i : Expr}
    {Q : Ty → Prop} (mode : ScalarMode s) (found : s.vars.find? (·.name == x) = some v) (ty : v.ty = .list u)
    (list : ∀ t es, i ≠ .list t es) (str : ∀ t, i ≠ .str t)
    (value : ∀ ref, CheckReads (checkExprAs prog ref i) (TypeCleanup.indexStateOf s) Q) :
    CheckReads (checkIndices prog (.index (.var x) i)) s (fun _ => Q .int) := by
  have index := listIndexReads u list str value
  intro c a s' ok
  refine index c a s' (checkIndices_elem (s := {s with changes := c}) found ty ?_ mode.quiet (fun mid run => ?_) ok)
  · rcases mode.phase with h | h <;> simp [h]
  · rw [(index c _ mid run).1]
    exact ⟨rfl, rfl, rfl⟩

/-- Reading an element of a list variable reads the state and gives the
type of the list's elements, and the list's initialization where the
checker validates ownership. -/
theorem elemPlaceReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty} (i : Expr)
    (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access) (ty : v.ty = .list u) :
    CheckReads (readPlace prog (.index (.var x) i)) s
      (fun t => t = u ∧ (Strict s → initialized v.uninit [] = true)) := by
  intro c t s' ok
  obtain ⟨rfl, rfl, init⟩ := readPlace_elem (s := {s with changes := c}) found access.notAlias ty ok
  exact ⟨rfl, rfl, init⟩

/-- Checking a read of an element of a list variable, whose elements are
scalars, by reference or by value, reads the state. It gives the type of
the elements, the list's initialization where the checker validates
ownership, and what checking the index gives of an `Int`. -/
theorem elemUse {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty} {i : Expr}
    {Q : Ty → Prop} (mode : ScalarMode s) (found : s.vars.find? (·.name == x) = some v)
    (access : ScalarAccess v.access) (ty : v.ty = .list u) (scalar : u = .int ∨ u = .bool)
    (list : ∀ t es, i ≠ .list t es) (str : ∀ t, i ≠ .str t)
    (value : ∀ ref, CheckReads (checkExprAs prog ref i) (TypeCleanup.indexStateOf s) Q) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef (.place (.index (.var x) i))) s
      (fun t => t = u ∧ (Strict s → initialized v.uninit [] = true) ∧ Q .int) := by
  rw [checkExprAs_place]
  apply CheckReads.bind (elemIndicesReads mode found ty list str value)
  intro _ index
  have read := elemPlaceReads (prog := prog) i found access ty
  cases asRef with
  | true =>
    rw [usePlace_true]
    exact read.weaken fun _ ⟨eq, init⟩ => ⟨eq, init, index⟩
  | false =>
    rw [usePlace_false, copyPlace_eq]
    apply CheckReads.bind read
    rintro _ ⟨rfl, init⟩
    intro c t s' ok
    rw [ScalarCheck.bindOk _ (ScalarCheck.implicitScalar scalar)] at ok
    cases ok
    exact ⟨rfl, rfl, init, index⟩

/-- A check that leaves the state as it was changes nothing but the
changes recorded: it reads the state. -/
theorem CheckReads.ofReadOnly {α : Type} {x : CheckM α} (h : CallInput.ReadOnly x) (s : Check.State) :
    CheckReads x s (fun _ => True) := by
  intro c a s' ok
  obtain rfl := h _ _ _ ok
  exact ⟨rfl, trivial⟩

/-- Checking the index of an element of a missing variable reads the
state, when its check reads the state in which indices are checked. -/
theorem missingIndexReads {prog : Program} {s : Check.State} {i : Expr} {Q : Ty → Prop}
    (value : CheckReads (checkExprAs prog false i) (TypeCleanup.indexStateOf s) Q) :
    CheckReads (checkIndex prog none i) s (fun _ => True) := by
  rw [Check.checkIndex_none]
  exact inIndexReads (CheckReads.bind value fun t _ =>
    (ScalarCheck.expectSame .call .int t).weaken fun _ _ => trivial)

/-- Checking an index of a list whose variable is missing fails if the
index's check preserves the frame. -/
theorem elemMissingReads {prog : Program} {s : Check.State} {x : Name} {i : Expr} {Q : Ty → Prop} {R : Ty → Prop}
    (missing : s.vars.find? (·.name == x) = none)
    (value : CheckReads (checkExprAs prog false i) (TypeCleanup.indexStateOf s) Q) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef (.place (.index (.var x) i))) s R := by
  have index := missingIndexReads value
  intro c t s' ok
  exact False.elim (Check.elemUnknown (s := {s with changes := c}) missing (fun mid run => by
    rw [(index c _ mid run).1]
    exact missing) ok)

/-- Reading an element of a named list variable, at an index whose own
check reads the state, reads the state. Success types the index at `Int`
and the element at the list's element type. -/
theorem checkedListElement {prog : Program} {s : Check.State} {L : List Name} {P : List (Name × Ty)}
    {x : Name} {i : Expr} (mode : ScalarMode s) (locals : LocalVars L P s.vars)
    (inL : x ∈ L) (notP : P.lookup x = none) (list : ∀ t es, i ≠ .list t es) (str : ∀ a, i ≠ .str a)
    (index : ∀ ref, CheckReads (checkExprAs prog ref i) (TypeCleanup.indexStateOf s)
      (ScalarTypedAs prog (Strict s) s.vars i)) (ref : Bool) :
    CheckReads (checkExprAs prog ref (.place (.index (.var x) i))) s
      (ScalarTypedAs prog (Strict s) s.vars (.place (.index (.var x) i))) := by
  cases found : s.vars.find? (·.name == x) with
  | none => exact elemMissingReads found (index false) ref
  | some v =>
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨access, u, ty, scalar⟩ :=
      locals.list (List.mem_of_find?_eq_some found) (name ▸ inL) (by rwa [name])
    exact (elemUse mode found access ty scalar list str index ref).weaken fun _ ⟨rfl, init, typed⟩ =>
      .elem found access ty scalar init typed

end MojoGrimoire.Soundness
