import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarCheckOperand
import MojoGrimoire.Soundness.ScalarTyping
import MojoGrimoire.Soundness.ScalarMutCheck
import MojoGrimoire.Soundness.StructArgCheck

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

/-- Comparing an argument's type with its parameter's reads the state,
and, where the argument's type converts to none as a function type does,
succeeds only when they are the same. -/
theorem expectSame {s : Check.State} (fit : Fit) (target t : Ty) (notFn : fnConverts t target = false) :
    CheckReads (expectArg fit target t) s (fun _ => t = target) := by
  unfold expectArg
  rw [notFn, Bool.or_false]
  by_cases h : target = t
  · subst h
    simp only [beq_self_eq_true]
    exact CheckReads.pure _ trivial
  · have ne : (target == t) = false := by simpa using h
    simp only [ne]
    exact CheckReads.fail _

/-- How many changes the state records reads it. -/
theorem markReads (s : Check.State) : CheckReads mark s (fun _ => True) :=
  CheckReads.bind (CheckReads.get s) (fun _ _ => CheckReads.pure _ trivial)

/-- Checking a variable by reference is reading its place. -/
theorem scalarCheckVariableRead (prog : Program) (x : Name) :
    checkExprAs prog true (.place (.var x)) = readPlace prog (.var x) := by
  rw [checkExprAs, indicesOf_var, pure_bind]
  rfl

/-- Checking a variable by value is copying its place. -/
theorem scalarCheckVariableCopy (prog : Program) (x : Name) :
    checkExprAs prog false (.place (.var x)) = copyPlace prog (.var x) := by
  rw [checkExprAs, indicesOf_var, pure_bind]
  rfl

/-- In a program of the fragment, a call has no place for a later
operand to change before it is read. -/
theorem lateLocs_call {prog : Program} (fragment : OpFunctions prog) {f : Name}
    (callee : structFree prog f = true ∨ constructs prog f = true) (args : List Expr) :
    lateLocs prog (.call f args) = pure [] := by
  have key : ∀ st, locOfAs prog st (.call f args) passedMutable =
      (do pure (if (← findVar f).isSome then some (([] : List Place), false) else none)) :=
    fun st => Check.locOfAs_call prog st f args passedMutable fun sig ok => fragment.noOrigins f sig callee ok
  have found : findVar f = (do pure ((← get).vars.find? (·.name == f))) := by
    funext s
    exact Check.findVar_run f s
  have none : ∀ v : Option VarState,
      ((if v.isSome then some (([] : List Place), false) else none).map (·.1)).getD [] = [] := by
    intro v; cases v <;> rfl
  rw [Check.lateLocs_call _ _ (lateGetter_field callee), Check.locsOf_eq, Check.locOf_eq]
  simp only [key, found, bind_assoc, pure_bind, none]
  funext s
  rfl

/-- The only late location of an argument is the place it is. -/
def scalarPlaces : Expr → List Place
  | .place p => [p]
  | _ => []

/-- An argument of the fragment is read late only from the place it is. -/
theorem scalarLateLocs {prog : Program} {P : List (Name × Ty)} (fragment : OpFunctions prog) {e : Expr}
    (h : opArg prog P e = true) : lateLocs prog e = pure (scalarPlaces e) := by
  rcases opArg_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨p, rfl⟩ | ⟨f, args, rfl, callee, -⟩ |
    ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _, _⟩
  · simp only [Check.lateLocs_int, Check.locsOf_eq, Check.locOf_eq, Check.locOfAs_int, scalarPlaces]; rfl
  · simp only [Check.lateLocs_bool, Check.locsOf_eq, Check.locOf_eq, Check.locOfAs_bool, scalarPlaces]; rfl
  · rw [Check.lateLocs_place]; rfl
  · exact lateLocs_call fragment callee _
  · simp only [Check.lateLocs_unary, Check.locsOf_eq, Check.locOf_eq, Check.locOfAs_unary, scalarPlaces]; rfl
  · simp only [Check.lateLocs_binary, Check.locsOf_eq, Check.locOf_eq, Check.locOfAs_binary, scalarPlaces]; rfl

/-- Checking again places read from, once every operand is evaluated,
only reads the state. -/
theorem recheckPlacesReads (prog : Program) (s : Check.State) (k : Nat) :
    ∀ ps : List Place, CheckReads (ps.forM fun p => do
      let _ ← readPlace prog p
      requireUnchanged prog p k) s (fun _ => True)
  | [] => CheckReads.pure _ trivial
  | p :: more => by
    rw [List.forM]
    exact CheckReads.bind (CheckReads.bind (readPlaceReads prog p s) fun _ _ =>
      requireUnchangedReads prog p k s) fun _ _ => recheckPlacesReads prog s k more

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
of `t` when that check gives no function type: the retry never succeeds. -/
theorem resultCopyRetry {s : Check.State} {e : Expr} {Q : Ty → Prop} (fit : Fit) (t : Ty)
    (check : Bool → CheckM Ty) (retry : CheckM Bool)
    (first : CheckReads (check false) s Q) (notFn : ∀ u, Q u → fnConverts u t = false) :
    CheckReads (resultCopyLast e fit t check retry) s (fun _ => Q t) := by
  unfold resultCopyLast
  apply CheckReads.bind (P := Q)
  · apply CheckReads.catchAll first
    intro err
    dsimp only
    repeat' first | exact CheckReads.fail _ | (apply CheckReads.afterAny; intro _ _) | split
  · intro u typed
    exact (expectSame fit t u (notFn u typed)).weaken fun _ ht => ht ▸ typed

/-- Where ownership is validated, an accepted read of a reference whose
only origin is the whole variable `y` finds `y` initialized. -/
theorem aliasRootInit {s : Check.State} {v : VarState} {y : Name}
    (init : s.live = true → s.phase = .flow →
      s.stale.contains v.name = false ∧ s.interior.contains v.name = false ∧
      ∀ o ∈ [Place.var y], ∃ w, s.vars.find? (·.name == (splitPlace o).1) = some w ∧
        initialized w.uninit (splitPlace o).2 = true) :
    Strict s → ∀ w, s.vars.find? (·.name == y) = some w → initialized w.uninit [] = true := by
  intro strict w root
  obtain ⟨w', root', ready⟩ := (init strict.1 strict.2).2.2 (.var y) (List.mem_singleton_self _)
  simp only [splitPlace] at root' ready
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
    · obtain ⟨rfl, same, init⟩ := Check.RefFacts.checkedAliasVar (s := {s with changes := c}) found alias ok
      subst same
      exact ⟨rfl, .refVar found alias scalar (aliasRootInit init)⟩

end ScalarCheck

end MojoGrimoire.Soundness
