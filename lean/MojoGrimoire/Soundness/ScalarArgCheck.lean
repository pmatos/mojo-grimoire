import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarCheckOperand
import MojoGrimoire.Soundness.ScalarTyping
import MojoGrimoire.Soundness.ScalarMutCheck
import MojoGrimoire.Soundness.StructArgCheck

/-!
Validating one argument of a call to a function with scalar and struct
parameters, in a program of the fragment. A scalar argument of a `read`
or `var` parameter is passed by value; one of a `mut` parameter must be a
variable. A construction passed to a `read` struct parameter is located
nowhere. Checking an argument reads the state, and types it at its
parameter's type. A place is read once every argument is checked, and so
is checked again then, which only reads the state.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarCheck

/-- Comparing an argument's type with its parameter's reads the state,
and succeeds only when they are the same. -/
theorem expectSame {s : Check.State} (fit : Fit) (target t : Ty) :
    CheckReads (expectArg fit target t) s (fun _ => t = target) := by
  unfold expectArg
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

/-- In a program of the fragment, a call has no location of its own:
it reads no getter late and returns no reference. -/
theorem locOfAs_call {prog : Program} (fragment : StructFunctions prog) {f : Name}
    (callee : structFree prog f = true ∨ constructs prog f = true) (args : List Expr) (st : Bool)
    (mutableOf : Place → CheckM Bool) :
    (do pure (((← locOfAs prog st (.call f args) mutableOf).map (·.1)).getD []) :
      CheckM (List Place)) = pure [] := by
  simp only [locOfAs]
  cases h : callSig prog f with
  | error =>
    funext s
    simp only [findVar, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind]
    cases (List.find? (fun x => x.name == f) s.vars).isSome <;> rfl
  | ok sig =>
    have none := fragment.noOrigins f sig callee h
    cases sig
    dsimp only at none
    subst none
    funext s
    simp only [findVar, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind]
    cases (List.find? (fun x => x.name == f) s.vars).isSome <;> rfl

/-- In a program of the fragment, a call has no place for a later
operand to change before it is read. -/
theorem lateLocs_call {prog : Program} (fragment : StructFunctions prog) {f : Name}
    (callee : structFree prog f = true ∨ constructs prog f = true) (args : List Expr) :
    lateLocs prog (.call f args) = pure [] := by
  simp only [lateLocs, lateGetter_field callee, Bool.false_eq_true, ite_false, locsOf, locOf]
  funext s
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get]
  exact congrFun (locOfAs_call fragment callee args s.strictOrigins passedMutable) s

/-- The only late location of an argument is the place it is. -/
def scalarPlaces : Expr → List Place
  | .place p => [p]
  | _ => []

/-- An argument of the fragment is read late only from the place it is. -/
theorem scalarLateLocs {prog : Program} {P : List (Name × Ty)} (fragment : StructFunctions prog) {e : Expr}
    (h : fieldArg prog P e = true) : lateLocs prog e = pure (scalarPlaces e) := by
  rcases fieldArg_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨p, _, _, rfl, _⟩ | ⟨f, args, rfl, callee, -⟩ |
    ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩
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
theorem scalarLiteralLocs {prog : Program} {P : List (Name × Ty)} {e : Expr} (he : fieldArg prog P e = true) :
    literalLocs prog e = pure [] := by
  cases e <;> first | rfl | simp [fieldArg, fieldExpr] at he

/-- Checking an operand as a value of the type `t`, with the retry after
an implicit copy, reads the state and gives what its first check gives
of `t`: the retry never succeeds. -/
theorem resultCopyRetry {s : Check.State} {e : Expr} {Q : Ty → Prop} (fit : Fit) (t : Ty)
    (check : Bool → CheckM Ty) (retry : CheckM Bool)
    (first : CheckReads (check false) s Q) :
    CheckReads (resultCopyLast e fit t check retry) s (fun _ => Q t) := by
  unfold resultCopyLast
  apply CheckReads.bind (P := Q)
  · apply CheckReads.catchAll first
    intro err
    dsimp only
    repeat' first | exact CheckReads.fail _ | (apply CheckReads.afterAny; intro _ _) | split
  · intro u typed
    exact (expectSame fit t u).weaken fun _ ht => ht ▸ typed

/-- Reading a scalar variable, one that is neither a list variable nor a
struct parameter, by reference or by value, reads the state and gives its
type, and its initialization where the checker validates ownership. -/
theorem variableUse {prog : Program} {s : Check.State} {x : Name} {L : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (locals : LocalVars L P s.vars) (out : x ∉ L) (notP : P.lookup x = none)
    (asRef : Bool) :
    CheckReads (checkExprAs prog asRef (.place (.var x))) s
      (ScalarTypedAs prog (Strict s) s.vars (.place (.var x))) := by
  intro c t s' ok
  cases found : s.vars.find? (·.name == x) with
  | none => rw [unknownVariable (s := {s with changes := c}) found] at ok; contradiction
  | some v =>
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨access, scalar⟩ :=
      locals.scalar (List.mem_of_find?_eq_some found) (name ▸ out) (by rw [name]; exact notP)
    obtain ⟨rfl, rfl, init⟩ := checkedVariableAs (s := {s with changes := c}) (mode.changes c) found access scalar ok
    exact ⟨rfl, .var found scalar init⟩

end ScalarCheck

end MojoGrimoire.Soundness
