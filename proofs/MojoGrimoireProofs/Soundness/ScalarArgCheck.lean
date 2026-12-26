import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarCheckOperand
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Soundness.StructArgCheck

/-!
Validating one argument of a call to a function with scalar and struct
parameters, in a program of the fragment. A scalar argument of a `read`
or `var` parameter is passed by value; one of a `mut` parameter must be a
variable, or a reference into a whole variable, whose cell is passed. A construction passed to a `read` struct parameter is located
nowhere. Checking an argument reads the state, and types it at its
parameter's type. A place is read once every argument is checked, and so
is checked again then, which only reads the state.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarCheck

/-- A type whose values convert to no other type: no text, function or view,
nor a number of another type than `Int`. -/
def fixedTy (t : Ty) : Bool :=
  match t with
  | .int | .bool | .noneType | .list _ => true
  | .struct _ => !holdsPointer t
  | _ => false

/-- A type that points to nothing converts to none that does, nor the other
way round, and neither does a struct whose name has no origins. -/
theorem pointerConverts_none {t target : Ty} (none : pointerTy? t = none ∨ pointerTy? target = none)
    (held : ∀ s, t = .struct s → (heldParts s).2.isEmpty = true) : pointerConverts t target = false := by
  unfold pointerConverts
  split
  · rename_i left right
    rcases none with h | h
    · rw [h] at left; cases left
    · rw [h] at right; cases right
  · split
    · simp [held _ rfl]
    · rfl
  · rfl

/-- No value of such a type converts. -/
theorem fixedTy_converts {t target : Ty} (fixed : fixedTy t = true) :
    converts t target = false ∧ nameConverts t target = false := by
  have pointer : pointerConverts t target = false := pointerConverts_none (.inl (by
      unfold fixedTy at fixed; split at fixed <;> first | rfl | contradiction))
    (by rintro s rfl; simpa [fixedTy, holdsPointer] using fixed)
  unfold fixedTy at fixed
  split at fixed
  case h_5 S =>
    cases target <;> simp [converts, fnConverts, viewConverts, pointer, nameConverts]
  all_goals first
    | contradiction
    | simp [converts, fnConverts, viewConverts, pointer, nameConverts]

theorem fixedTy_value {t : Ty} (value : ValueTy t) : fixedTy t = true := by
  rcases value with rfl | rfl | rfl <;> rfl

/-- Whether a value of the type `t` converts to no other type and is no vector
that a call of fit `fit` takes for an index. -/
def fixedIn (fit : Fit) (t : Ty) : Bool := fixedTy t && !numberIndex fit .int t

/-- A call that takes no vector for an index takes none of any type. -/
theorem fixedIn_call {fit : Fit} {t : Ty} (call : indexFit fit = false) (fixed : fixedTy t = true) :
    fixedIn fit t = true := by
  have none : numberIndex fit .int t = false := by
    show (_ && indexFit fit) = false
    rw [call, Bool.and_false]
  simp only [fixedIn, fixed, none, Bool.not_false, Bool.and_self]

/-- A number, a `Bool` and `None` are no vectors that stand for an index. -/
theorem fixedIn_value {fit : Fit} {t : Ty} (value : ValueTy t) : fixedIn fit t = true := by
  rcases value with rfl | rfl | rfl <;> simp [fixedIn, fixedTy, numberIndex, Ty.vector?]

/-- Expressions of the fragment have types that convert to no other. -/
theorem typed_fixed {prog : Program} {strict : Prop} {vars : List VarState} {e : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict vars e t) : fixedTy t = true := by
  have value : NotConstruct prog e → ValueTy t := typed.valueTy
  cases typed with
  | construct found | initializer found => simp only [fixedTy, holdsPointer_struct found.2, Bool.not_false]
  | call _ _ result => exact fixedTy_value result
  | len | lenList | print => rfl
  | int | bool | var | refVar | elem | unary | binary | short | field =>
    exact fixedTy_value (value (fun _ _ eq => by cases eq))

/-- The same in a call of fit `fit`, for a call that takes no vector for an index
or an expression that constructs no struct. -/
theorem typed_fixedIn {prog : Program} {strict : Prop} {vars : List VarState} {e : Expr} {t : Ty} {fit : Fit}
    (taken : indexFit fit = false ∨ NotConstruct prog e) (typed : ScalarTypedAs prog strict vars e t) :
    fixedIn fit t = true :=
  taken.elim (fun call => fixedIn_call call (typed_fixed typed)) fun plain => fixedIn_value (typed.valueTy plain)

/-- A condition or an operand that must be a `Bool` is one: no other type
converts to it. -/
theorem expectBool {s : Check.State} (t : Ty) : CheckReads (expect .bool t) s (fun _ => t = .bool) := by
  unfold expect
  by_cases h : Ty.bool = t
  · subst h
    simp only [beq_self_eq_true, Bool.true_or, ite_true]
    exact CheckReads.pure _ trivial
  · have ne : (Ty.bool == t) = false := by simpa using h
    have pointer : pointerConverts t .bool = false := by
      unfold pointerConverts
      split
      · rename_i right; cases right
      · split
        · contradiction
        · rfl
      · rfl
    have none : converts t .bool = false := by cases t <;> simp [converts, fnConverts, viewConverts, pointer]
    simp only [ne, none, Bool.or_false, Bool.false_eq_true, ite_false]
    exact CheckReads.fail _

/-- A value whose type converts to no other passes the check of an assigned
place exactly when the types agree. -/
theorem expectAssigned {s : Check.State} (target t : Ty) (fixed : fixedTy t = true) :
    CheckReads (expect target t) s (fun _ => t = target) := by
  obtain ⟨none, -⟩ := fixedTy_converts (target := target) fixed
  unfold expect
  simp only [none, Bool.or_false]
  by_cases h : target = t
  · subst h
    simp only [beq_self_eq_true, ite_true]
    exact CheckReads.pure _ trivial
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ite_false]
    exact CheckReads.fail _

/-- The same for a value assigned to a place, whose misfit has an error of its
own when the type is a pointer. -/
theorem fitsAssigned {s : Check.State} (target t : Ty) (fixed : fixedTy t = true) :
    CheckReads (unless target == t || converts t target do throw (misfitPointer target t) : CheckM Unit) s
      (fun _ => t = target) := by
  obtain ⟨none, -⟩ := fixedTy_converts (target := target) fixed
  simp only [none, Bool.or_false]
  by_cases h : target = t
  · subst h
    simp only [beq_self_eq_true, ite_true]
    exact CheckReads.pure _ trivial
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ite_false]
    exact CheckReads.fail _

/-- An argument whose type converts to no other has its parameter's type. -/
theorem expectSame {s : Check.State} (fit : Fit) (target t : Ty) (fixed : fixedIn fit t = true) :
    CheckReads (expectArg fit target t) s (fun _ => t = target) := by
  simp only [fixedIn, Bool.and_eq_true, Bool.not_eq_true'] at fixed
  obtain ⟨none, named⟩ := fixedTy_converts (target := target) fixed.1
  have index : numberIndex fit target t = false := by
    by_cases int : target = .int
    · exact int ▸ fixed.2
    · simp [numberIndex, int]
  unfold expectArg
  simp only [index, none, named, Bool.or_false, Bool.false_eq_true, ite_false]
  by_cases h : target = t
  · subst h
    simp only [beq_self_eq_true, ite_true]
    exact CheckReads.pure _ trivial
  · have ne : (target == t) = false := by simpa using h
    simp only [ne, Bool.false_eq_true, ite_false]
    exact CheckReads.fail _

/-- How many changes the state records reads it. -/
theorem markReads (s : Check.State) : CheckReads mark s (fun _ => True) :=
  CheckReads.bind (CheckReads.get s) (fun _ _ => CheckReads.pure _ trivial)

/-- Checking a variable by reference is reading its place. -/
theorem scalarCheckVariableRead (prog : Program) (x : Name) :
    checkExprAs prog true (.place (.var x)) = readPlace prog (.var x) := by
  rw [Check.checkExprAs_placeRef, indicesOf_var, pure_bind]

/-- Checking a variable by value is copying its place, and recording what a copy that is a call
may change through the pointers in the value. -/
theorem scalarCheckVariableCopy (prog : Program) (x : Name) :
    checkExprAs prog false (.place (.var x)) =
      (do reachWhen prog (.place (.var x)) (← copyPlace prog (.var x)) (copyCalls prog ·)) := by
  rw [checkExprAs, indicesOf_var, pure_bind]
  rfl

/-- Finding the places that an argument is read from late reads the state. -/
theorem lateLocsReads (prog : Program) (e : Expr) (s : Check.State) :
    CheckReads (lateLocs prog e) s (fun _ => True) :=
  CheckReads.ofReadOnly (lateLocs_readonly prog e) s

/-- Checking again places read from, once every operand is evaluated,
only reads the state. -/
theorem recheckPlacesReads (prog : Program) (s : Check.State) (k : Nat) :
    ∀ ps : List Place, CheckReads (ps.forM fun p => do
      requireReadable prog p
      requireUnchanged prog p k) s (fun _ => True)
  | [] => CheckReads.pure _ trivial
  | p :: more => by
    rw [List.forM]
    exact CheckReads.bind (CheckReads.bind (CheckReads.ofReadOnly (TypeCleanup.readable_readonly prog p) s) fun _ _ =>
      CheckReads.ofReadOnly (requireUnchanged_readonly prog p k) s) fun _ _ => recheckPlacesReads prog s k more

/-- Checking again the places that operands are read from, once every
operand is evaluated, only reads the state. -/
theorem recheckLocsReads (prog : Program) (s : Check.State) :
    ∀ ls : List (List Place × Nat), CheckReads (recheckLocs prog ls) s (fun _ => True)
  | [] => by rw [Check.recheckLocs_nil]; exact CheckReads.pure _ trivial
  | (ps, k) :: rest => by
    rw [Check.recheckLocs_cons]
    exact CheckReads.bind (recheckPlacesReads prog s k ps) fun _ _ => recheckLocsReads prog s rest

/-- An argument of the fragment is no literal read late. -/
theorem scalarLiteralLocs {prog : Program} {P : List (Name × Ty)} {e : Expr} (he : opArg prog P e = true) :
    literalLocs prog e = pure [] := by
  cases e <;> first | rfl | simp [opArg, opExpr] at he

/-- Checking an operand as a value of the type `t`, with the retry after
an implicit copy, reads the state and gives what its first check gives
of `t`: the retry never succeeds. -/
theorem resultCopyRetry {s : Check.State} {e : Expr} {Q : Ty → Prop} (fit : Fit) (t : Ty)
    (check : Bool → CheckM Ty) (retry : CheckM Bool)
    (fixed : ∀ u, Q u → fixedIn fit u = true) (first : CheckReads (check false) s Q) :
    CheckReads (resultCopyLast e fit t check retry) s (fun _ => Q t) := by
  unfold resultCopyLast
  apply CheckReads.bind (P := Q)
  · apply CheckReads.catchAll first
    intro err
    dsimp only
    repeat' first | exact CheckReads.fail _ | (apply CheckReads.afterAny; intro _ _) | split
  · intro u typed
    exact (expectSame fit t u (fixed u typed)).weaken fun _ ht => ht ▸ typed

/-- Where ownership is validated, an accepted read of a reference whose
only origin is the whole variable `y` finds `y` initialized. -/
theorem aliasRootInit {s : Check.State} {v : VarState} {y : Name}
    (init : s.live = true → s.phase = .flow →
      s.stale.contains v.name = false ∧
      ∀ z, .var z ∈ [Place.var y] → ∃ w, s.vars.find? (·.name == z) = some w ∧ initialized w.uninit [] = true) :
    Strict s → ∀ w, s.vars.find? (·.name == y) = some w → initialized w.uninit [] = true := by
  intro strict w root
  obtain ⟨w', root', ready⟩ := (init strict.1 strict.2).2 y (List.mem_singleton_self _)
  rw [root] at root'
  cases root'
  exact ready

/-- Reading a scalar variable, one that is neither a list variable nor a
struct parameter, by reference or by value, reads the state and gives its
type. Where the checker validates ownership, the variable is initialized,
or, when it is a reference, the variable it points into is. -/
theorem variableUse {prog : Program} {s : Check.State} {x : Name} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (locals : LocalVars L R P s.vars) (out : x ∉ L)
    (notP : P.lookup x = none) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef (.place (.var x))) s
      (ScalarTypedAs prog (Strict s) s.vars (.place (.var x))) := by
  intro c t s' ok
  cases found : s.vars.find? (·.name == x) with
  | none => rw [unknownVariable (s := {s with changes := c}) found] at ok; contradiction
  | some v =>
    have mem := List.mem_of_find?_eq_some found
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    rcases locals v mem with ⟨-, notR, -⟩ | ⟨-, -, -, scalar, y, m, sub, alias⟩
    · obtain ⟨access, scalar⟩ := locals.scalar mem (name ▸ out) notR (by rw [name]; exact notP)
      obtain ⟨rfl, rfl, init⟩ :=
        checkedVariableAs (s := {s with changes := c}) (mode.changes c) found access scalar ok
      exact ⟨rfl, .var found access scalar init⟩
    · obtain ⟨rfl, same, init⟩ := Check.RefFacts.checkedAliasVar (s := {s with changes := c}) found alias.1
        (by rcases scalar with ty | ty <;> rw [ty] <;> rfl) ok
      subst same
      exact ⟨rfl, .refVar found alias.1 scalar (aliasRootInit init)⟩

/-- A check run with the mark of a standing literal set reads the state when
it does so from the state with that mark. -/
theorem standingReads {α : Type} {x : CheckM α} {s : Check.State} {b : Bool} {P : α → Prop}
    (h : CheckReads x (booked s ⟨s.slotted, s.slotFrom, b, s.owed⟩) P) : CheckReads (withStanding b x) s P := by
  intro c a s' ok
  change (x {s with changes := c, standing := b}).bind _ = _ at ok
  cases hx : x {s with changes := c, standing := b} with
  | error err => simp [hx, Except.bind] at ok
  | ok pair =>
    obtain ⟨r, mid⟩ := pair
    obtain ⟨eq, holds⟩ := h c r mid hx
    rw [hx] at ok
    cases ok
    refine ⟨?_, holds⟩
    change ({mid with standing := s.standing} : Check.State) = _
    rw [eq]

/-- Converting the literals of an assigned value only reads the state. -/
theorem convertLiteral_reads (prog : Program) (t : Ty) (e : Expr) (s : Check.State) :
    CheckReads (convertLiteral prog t e) s (fun _ => True) := by
  intro c a s' ok
  unfold convertLiteral at ok
  split at ok
  · split at ok
    · cases ok; exact ⟨rfl, trivial⟩
    · obtain ⟨before, mid, got, rest⟩ := Check.CallInput.bind_success ok
      cases got
      obtain ⟨_, last, _, restored⟩ := Check.CallInput.bind_success rest
      cases restored
      exact ⟨rfl, trivial⟩
  · cases ok; exact ⟨rfl, trivial⟩

end ScalarCheck

end MojoGrimoire.Soundness
