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
  rcases opArg_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨p, _, _, rfl, _⟩ | ⟨f, args, rfl, callee, -⟩ |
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
theorem scalarLiteralLocs {prog : Program} {P : List (Name × Ty)} {e : Expr} (he : opArg prog P e = true) :
    literalLocs prog e = pure [] := by
  cases e <;> first | rfl | simp [opArg, opExpr] at he

/-- The places remembered by print arguments of the fragment, with their
marks. -/
theorem printLocs {prog : Program} {P : List (Name × Ty)} (fragment : OpFunctions prog) (args : List Expr)
    (ks : List Nat) (fields : ∀ e ∈ args, opArg prog P e = true) :
    ((args.zip ks).mapM (fun (e,j) => do pure (← lateLocs prog e, j)) : CheckM _) =
      pure ((args.zip ks).map fun (e, j) => (scalarPlaces e, j)) := by
  induction args generalizing ks with
  | nil => rfl
  | cons a tail ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      simp only [List.zip_cons_cons, List.mapM_cons, scalarLateLocs fragment (fields a (.head _)),
        ih ks (fun b mem => fields b (.tail _ mem)), pure_bind, List.map_cons]

/-- Rechecking the places of print arguments of the fragment, at any
marks, only reads the state. -/
theorem printRecheck {prog : Program} {P : List (Name × Ty)} {s : Check.State} (fragment : OpFunctions prog)
    (args : List Expr) (ks : List Nat) (fields : ∀ e ∈ args, opArg prog P e = true) :
    CheckReads (recheckPlaces prog args ks) s (fun _ => True) := by
  simp only [Check.recheckPlaces_eq, printLocs fragment args ks fields, pure_bind]
  exact recheckLocsReads prog s _

/-- A print argument of the fragment contains no literal storage that
needs a delayed check. -/
theorem printLiterals {P : List (Name × Ty)} (prog : Program) (args : List Expr) (ks : List Nat)
    (fields : ∀ e ∈ args, opArg prog P e = true) :
    recheckLiterals prog args ks = pure () := by
  induction args generalizing ks with
  | nil => rfl
  | cons a tail ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      simp [recheckLiterals, scalarLiteralLocs (fields a (.head _)),
        ih ks (fun b mem => fields b (.tail _ mem))]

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
