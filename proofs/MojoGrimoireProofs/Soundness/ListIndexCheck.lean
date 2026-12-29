import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Soundness.ElemOrderReads
import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Soundness.PassedReads

/-!
Checking a read of an element `xs[i]` of a list variable, in the type and
flow phases. The index is checked as an argument
of type `Int`, and the list must be initialized where the checker
validates ownership. A negative constant index is
rejected only once the functions are instantiated, so a proof about the
type and flow phases does not use it: an index out of bounds, negative or
not, ends a run with an error that soundness permits. The facts here take
what checking the index gives, whatever the expressions of the fragment.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Checking an index of a list that is no literal or string reads the
state, and gives what its check gives of an `Int`. -/
theorem listIndexReads {prog : Program} {s : Check.State} {i : Expr} {Q : Ty → Prop} (u : Ty)
    (list : ∀ t es, i ≠ .list t es) (str : ∀ t, i ≠ .str t)
    (fixed : ∀ t, Q t → ScalarCheck.fixedIn (.overload "__getitem__") t = true) (value : ∀ ref, CheckReads (checkExprAs prog ref i) s Q) :
    CheckReads (checkIndex prog (some (.list u)) i) s (fun _ => Q .int) := by
  by_cases place : ∃ p, i = .place p
  · obtain ⟨p, rfl⟩ := place
    rw [checkIndex_place]
    apply CheckReads.indexOrder
    apply ScalarCheck.passedPlace fun t s r h => ScalarCheck.failsFirst (expectArg_pointer (target := .int) h rfl nofun) s r
    apply CheckReads.bind (value true)
    intro t typed
    apply CheckReads.bind (ScalarCheck.expectSame _ .int t (fixed _ typed))
    rintro _ rfl
    exact CheckReads.bind (CheckReads.ofReadOnly (lateLocs_readonly prog _) s) fun _ _ =>
      CheckReads.bind (ScalarCheck.markReads _) fun _ _ => CheckReads.pure _ typed
  · rw [checkIndex_value prog u (fun p eq => place ⟨p, eq⟩) list str]
    exact ScalarCheck.resultCopyRetry _ .int (checkExprAs prog · i) _ fixed (value false)

/-- Checking the indices of an element of a list variable reads the state,
and gives what checking the index gives of an `Int`. -/
theorem elemIndicesReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty} {i : Expr}
    {Q : Ty → Prop} (mode : ScalarMode s) (found : s.vars.find? (·.name == x) = some v) (ty : v.ty = .list u)
    (scalar : u = .int ∨ u = .bool) (list : ∀ t es, i ≠ .list t es) (str : ∀ t, i ≠ .str t)
    (fixed : ∀ t, Q t → ScalarCheck.fixedIn (.overload "__getitem__") t = true)
    (value : ∀ k ref, CheckReads (checkExprAs prog ref i) (booked s k) Q) :
    CheckReads (checkIndices prog (.index (.var x) i)) s (fun _ => Q .int) := by
  have index := CheckReads.slotted false (listIndexReads u list str fixed (value ⟨false, s.slotFrom, s.standing, s.owed⟩))
  intro c a s' ok
  refine index c a s' (checkIndices_elem (s := {s with changes := c}) found ty
    (by rcases scalar with rfl | rfl <;> rfl) ?_ (fun mid run => ?_) ok)
  · rcases mode.phase with h | h <;> simp [h]
  · rw [(index c _ mid run).1]
    exact ⟨rfl, rfl⟩

/-- Reading an element of a list variable reads the state and gives the
type of the list's elements, and the list's initialization where the
checker validates ownership. -/
theorem elemPlaceReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty} (i : Expr)
    (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access) (ty : v.ty = .list u) :
    CheckReads (readPlace prog (.index (.var x) i)) s
      (fun t => t = u ∧ (Strict s → initialized v.uninit [] = true)) := by
  intro c t s' ok
  obtain ⟨rfl, rfl, init⟩ := readPlace_elem (s := {s with changes := c}) found access.notAlias
    (by rcases access with h | h | h <;> simp [h]) ty ok
  exact ⟨rfl, rfl, init⟩

/-- Checking a read of an element of a list variable, whose elements are
scalars, by reference or by value, reads the state. It gives the type of
the elements, the list's initialization where the checker validates
ownership, and what checking the index gives of an `Int`. -/
theorem elemUse {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty} {i : Expr}
    {Q : Ty → Prop} (mode : ScalarMode s) (found : s.vars.find? (·.name == x) = some v)
    (access : ScalarAccess v.access) (ty : v.ty = .list u) (scalar : u = .int ∨ u = .bool)
    (list : ∀ t es, i ≠ .list t es) (str : ∀ t, i ≠ .str t)
    (fixed : ∀ t, Q t → ScalarCheck.fixedIn (.overload "__getitem__") t = true)
    (value : ∀ k ref, CheckReads (checkExprAs prog ref i) (booked s k) Q) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef (.place (.index (.var x) i))) s
      (fun t => t = u ∧ (Strict s → initialized v.uninit [] = true) ∧ Q .int) := by
  have indices := elemIndicesReads mode found ty scalar list str fixed value
  have read := elemPlaceReads (prog := prog) i found access ty
  cases asRef with
  | true =>
    rw [checkExprAs_placeRef]
    exact CheckReads.bind indices fun _ index => read.weaken fun _ ⟨eq, init⟩ => ⟨eq, init, index⟩
  | false =>
    rw [checkExprAs_place]
    apply CheckReads.bind indices
    intro _ index
    rw [usePlace_false, copyPlace_eq]
    simp only [bind_assoc, pure_bind]
    apply CheckReads.bind read
    rintro t ⟨rfl, init⟩
    have plain : holdsPointer t = false := by rcases scalar with rfl | rfl <;> rfl
    have copied := reachWhen_copy prog plain false (.place (.index (.var x) i))
    rw [copied]
    intro c t s' ok
    rw [ScalarCheck.bindOk _ (ScalarCheck.implicitScalar scalar)] at ok
    cases ok
    exact ⟨rfl, rfl, init, index⟩

/-- Reading an element of a list whose variable is missing fails, so it
reads the state. -/
theorem elemMissingReads {prog : Program} {s : Check.State} {x : Name} {i : Expr} {R : Ty → Prop}
    (missing : s.vars.find? (·.name == x) = none) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef (.place (.index (.var x) i))) s R := by
  intro c t s' ok
  exact False.elim (Check.elemUnknown (s := {s with changes := c}) missing ok)

/-- Reading an element of a named list variable, at an index whose own
check reads the state, reads the state. Success types the index at `Int`
and the element at the list's element type. -/
theorem checkedListElement {prog : Program} {s : Check.State} {L R : List Name} {P : List (Name × Ty)}
    {x : Name} {i : Expr} (mode : ScalarMode s) (locals : LocalVars L R P s.vars)
    (inL : x ∈ L) (notP : P.lookup x = none) (list : ∀ t es, i ≠ .list t es) (str : ∀ a, i ≠ .str a) (plain : NotConstruct prog i)
    (index : ∀ k ref, CheckReads (checkExprAs prog ref i) (booked s k)
      (ScalarTypedAs prog (Strict s) s.vars i)) (ref : Bool) :
    CheckReads (checkExprAs prog ref (.place (.index (.var x) i))) s
      (ScalarTypedAs prog (Strict s) s.vars (.place (.index (.var x) i))) := by
  cases found : s.vars.find? (·.name == x) with
  | none => exact elemMissingReads found ref
  | some v =>
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨access, u, ty, scalar⟩ :=
      locals.list (List.mem_of_find?_eq_some found) (name ▸ inL) (by rwa [name])
    exact (elemUse mode found access ty scalar list str (fun _ h => ScalarCheck.typed_fixedIn (.inr plain) h) index ref).weaken fun _ ⟨rfl, init, typed⟩ =>
      .elem found access ty scalar init typed

/-- An element of a named list variable holds no pointer. -/
theorem plainElement {prog : Program} {s : Check.State} {L R : List Name} {P : List (Name × Ty)}
    {x : Name} {i : Expr} (mode : ScalarMode s) (locals : LocalVars L R P s.vars)
    (inL : x ∈ L) (notP : P.lookup x = none) (list : ∀ t es, i ≠ .list t es) (str : ∀ a, i ≠ .str a) (plain : NotConstruct prog i)
    (index : ∀ k ref, CheckReads (checkExprAs prog ref i) (booked s k)
      (ScalarTypedAs prog (Strict s) s.vars i)) : ScalarCheck.PlainPlace prog s (.index (.var x) i) := by
  cases found : s.vars.find? (·.name == x) with
  | none =>
    refine ⟨fun c a s' ok => ?_, fun c a s' ok => ?_⟩
    · exact False.elim (Check.checkIndices_missing (s := {s with changes := c}) found ok)
    · rw [placeTy_index] at ok
      obtain ⟨_, _, base, -⟩ := Check.CallInput.bind_success ok
      rw [placeTy_var] at base
      obtain ⟨_, _, look, -⟩ := Check.CallInput.bind_success base
      rw [Check.lookup_run] at look
      simp only [found] at look
      cases look
  | some v =>
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨access, u, ty, scalar⟩ :=
      locals.list (List.mem_of_find?_eq_some found) (name ▸ inL) (by rwa [name])
    exact ⟨(elemIndicesReads mode found ty scalar list str (fun _ h => ScalarCheck.typed_fixedIn (.inr plain) h) index).weaken fun _ _ => trivial,
      fun c t s' ok => by
        rw [Check.placeTy_elem (s := {s with changes := c}) found ty] at ok
        cases ok
        exact ⟨rfl, by rcases scalar with rfl | rfl <;> rfl⟩⟩

end MojoGrimoire.Soundness
