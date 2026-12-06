import MojoGrimoire.Soundness.CheckerReads
import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarTyping
import MojoGrimoire.Soundness.ScalarArgCheck
import MojoGrimoire.Soundness.ListLenCheck

/-!
Validating a call with scalar arguments, in a program of the fragment
of list locals, wherever it appears: as a statement, as an operand or as a
value. Every step of the check reads the state and changes nothing but
the changes it records: the only locations passed are the variables
passed `mut`, which must be distinct, and which the call records as
changed. Success finds the function that the call runs,
which no variable hides, and types each argument at its parameter's type
and the call at the function's result type; a call of `len` that no
function of the program declares is the standard library's `len`, of an
`Int` or of a list variable, and of the type `Int`. The call gives no reference,
so the check is the same however the call's value is used.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- In a frame of scalars and lists, a successful check that rejects a
called variable finds no variable of the name `f`: neither an `Int`, a
`Bool` nor a list can be called. -/
theorem rejectCalledVar_unbound (prog : Program) {s : Check.State} (f : Name) (typing : CheckM Unit)
    (locals : ∀ v ∈ s.vars, (v.ty = .int ∨ v.ty = .bool) ∨ ∃ u, v.ty = .list u) :
    CheckReads (rejectCalledVar prog f typing) s (fun _ => s.vars.find? (·.name == f) = none) := by
  unfold rejectCalledVar findVar
  apply CheckReads.bind (P := fun r => r = s.vars.find? (·.name == f))
  · exact CheckReads.bind (CheckReads.get s) fun _ same => CheckReads.pure _ (by rw [same])
  rintro _ rfl
  cases found : s.vars.find? (·.name == f) with
  | none => exact (CheckReads.rejectMisfit _ _ _).weaken fun _ _ => rfl
  | some v =>
    rcases locals v (List.mem_of_find?_eq_some found) with (ty | ty) | ⟨u, ty⟩ <;>
      simp only [Option.map_some, ty, lacks, hasMethod] <;> exact CheckReads.rejectAfter _ _

/-- A step that restores the state it started from, with any changes
recorded, reads it. -/
theorem setBack {α : Type} (x : CheckM α) (s : Check.State) (k : List Shape) :
    CheckReads (x >>= fun _ => set {s with changes := k}) s (fun _ => True) := by
  intro c b s' ok
  change (x {s with changes := c}).bind _ = _ at ok
  cases hx : x {s with changes := c} with
  | error err => simp [hx, Except.bind] at ok
  | ok pair =>
    rw [hx] at ok
    change Except.ok ((), {s with changes := k}) = _ at ok
    cases ok
    exact ⟨rfl, trivial⟩

/-- Typing the arguments of a call before its first, a place, restores
the state. -/
theorem typeFirstReads (prog : Program) (f : Name) (recv : CheckM Unit)
    (rest : List (Expr × CheckM Ty)) (s : Check.State) :
    CheckReads (typeFirst prog f recv rest) s (fun _ => True) := by
  unfold typeFirst
  apply CheckReads.bindGet
  intro c
  dsimp only
  have restore : CheckReads (set {s with changes := c} : CheckM PUnit) s (fun _ => True) :=
    fun _ _ _ ok => by
      cases ok
      exact ⟨rfl, trivial⟩
  split
  · exact setBack _ _ _
  · split
    · exact setBack _ _ _
    · exact restore

/-- Looking up a variable reads the state. -/
theorem lookupReads (x : Name) (s : Check.State) :
    CheckReads (Check.lookup x) s (fun _ => True) := by
  unfold Check.lookup findVar
  apply CheckReads.bind (P := fun _ => True)
  · exact CheckReads.bind (CheckReads.get s) fun _ _ => CheckReads.pure _ trivial
  · intro r _
    cases r <;> first | exact CheckReads.fail _ | exact CheckReads.pure _ trivial

/-- Requiring that the receiver of an in-place method may change reads
the state. -/
theorem requireInPlaceReads (f : Name) (args : List Expr) (s : Check.State) :
    CheckReads (requireInPlace f args) s (fun _ => True) := by
  unfold requireInPlace
  split
  · unfold requireMutable
    apply CheckReads.bind (lookupReads _ s)
    intro _ _
    split
    · exact CheckReads.pure _ trivial
    · exact CheckReads.fail _
  · exact CheckReads.pure _ trivial

/-- Checking again, once every argument is evaluated, the variables that
scalar arguments are read from reads the state: no change recorded since
they were checked invalidates a whole variable. -/
theorem scalarRecheckLocs {prog : Program} {s : Check.State} {L : List Name} (mode : ScalarMode s)
    (locals : LocalVars L s.vars) (args : List Expr)
    (scalar : ∀ a ∈ args, scalarExpr a = true) (avoid : ∀ a ∈ args, avoids L a = true) :
    ∀ ls : List (List Place × Nat), ls.map Prod.fst = args.map ScalarCheck.scalarPlaces →
      CheckReads (recheckLocs prog ls) s (fun _ => True) := by
  unfold recheckLocs
  induction args with
  | nil =>
    rintro (_ | _) h
    · exact CheckReads.pure _ trivial
    · simp at h
  | cons a rest ih =>
    rintro (_ | ⟨⟨ps, k⟩, ls⟩) h
    · simp at h
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, hrest⟩ := h
    apply CheckReads.bind (P := fun _ => True) _ fun _ _ =>
      ih (fun b mem => scalar b (.tail _ mem)) (fun b mem => avoid b (.tail _ mem)) ls hrest
    cases a with
    | place p =>
      obtain ⟨x, rfl⟩ := scalarPlace_var (scalar _ (.head _))
      have out : x ∉ L := by simpa [avoids] using avoid _ (.head _)
      exact ScalarCheck.recheckOne k rfl (fun v mem => (locals v mem).1)
        (ScalarCheck.variableUse mode locals out true)
    | _ => exact CheckReads.pure _ trivial

/-- Checking again the literals among scalar arguments reads the state:
there are none. -/
theorem scalarRecheckLiterals (prog : Program) (s : Check.State) :
    ∀ (args : List Expr) (ks : List Nat), (∀ a ∈ args, scalarExpr a = true) →
      CheckReads (recheckLiterals prog args ks) s (fun _ => True)
  | a :: rest, k :: ks, scalar => by
    rw [recheckLiterals]
    rw [ScalarCheck.scalarLiteralLocs (scalar a (.head _)), pure_bind, List.forIn_nil, pure_bind]
    exact scalarRecheckLiterals prog s rest ks fun b mem => scalar b (.tail _ mem)
  | [], _, _ | _ :: _, [], _ => by rw [recheckLiterals.eq_def]; exact CheckReads.pure _ trivial

/-- The standard library's `len` of a scalar argument that `reading`
checks: the check reads the state, and succeeds only for an `Int`, whose
length is one. -/
theorem lenCallReads {prog : Program} {s : Check.State} {e : Expr} (scalar : scalarExpr e = true)
    (typing : CheckM Unit) {reading : CheckM Ty}
    (read : CheckReads reading s (ScalarTypedAs prog (Strict s) s.vars e)) :
    CheckReads (lenCall prog [e] typing reading) s
      (fun t => t = .int ∧ ScalarTypedAs prog (Strict s) s.vars e .int) := by
  unfold lenCall
  dsimp only
  apply CheckReads.bind (ScalarCheck.operandTyReads scalar)
  intro _ _
  apply CheckReads.bind (P := fun _ => True)
  · unfold rejectMisfit
    split
    · exact CheckReads.rejectAfter _ _
    · exact CheckReads.pure _ trivial
  · intro _ _
    apply CheckReads.bind read
    intro t typed
    rcases typed.valueTy with rfl | rfl | rfl
    · exact CheckReads.pure _ ⟨rfl, typed⟩
    · exact CheckReads.fail _
    · exact CheckReads.fail _

/-- In a program of scalar functions that declares no function named
`len`, validating the standard library's `len` of a scalar argument,
whose own checks read the state, reads the state. The argument is read
where it is when it is a place, and otherwise checked once it is located.
Success types the call as `len` of an `Int`. -/
theorem lenOperand {prog : Program} {s : Check.State} {e : Expr} {reading : CheckM Ty}
    (fragment : ListFunctions prog) (builtin : findCallee prog "len" = none)
    (unbound : s.vars.find? (·.name == "len") = none) (scalar : scalarExpr e = true)
    (check : ∀ ref, CheckReads (checkExprAs prog ref e) s (ScalarTypedAs prog (Strict s) s.vars e))
    (place : ∀ p, e = .place p → reading = checkExprAs prog true e)
    (other : (∀ p, e ≠ .place p) → reading = do checkExprAs prog (← locOf prog e).isSome e) :
    CheckReads (lenCall prog [e] (typeArgs prog [e]) reading) s
      (ScalarTypedAs prog (Strict s) s.vars (.call "len" [e])) := by
  have read : CheckReads reading s (ScalarTypedAs prog (Strict s) s.vars e) := by
    by_cases hp : ∃ p, e = .place p
    · obtain ⟨p, hp⟩ := hp
      rw [place p hp]
      exact check true
    · have notPlace : ∀ p, e ≠ .place p := fun p h => hp ⟨p, h⟩
      rw [other notPlace]
      exact CheckReads.bind ((ScalarCheck.scalarLocOfGet fragment scalar notPlace _).weaken
        fun _ _ => trivial) fun r _ => check _
  exact (lenCallReads scalar _ read).weaken fun _ ⟨eq, typed⟩ => eq ▸ .len fragment.1 builtin unbound typed

/-- In a program of the fragment that declares no function named `len`,
validating the standard library's `len` of a scalar argument, or of a
list variable, reads the state. Success types the call as `len` of an
`Int` or of a list variable. -/
theorem lenAnyOperand {prog : Program} {s : Check.State} {e : Expr} {reading : CheckM Ty}
    {L : List Name} (mode : ScalarMode s) (fragment : ListFunctions prog) (locals : LocalVars L s.vars)
    (builtin : findCallee prog "len" = none)
    (unbound : s.vars.find? (·.name == "len") = none) (scalar : scalarExpr e = true)
    (avoid : avoids L (.call "len" [e]) = true)
    (check : avoids L e = true → ∀ ref,
      CheckReads (checkExprAs prog ref e) s (ScalarTypedAs prog (Strict s) s.vars e))
    (place : ∀ p, e = .place p → reading = checkExprAs prog true e)
    (other : (∀ p, e ≠ .place p) → reading = do checkExprAs prog (← locOf prog e).isSome e) :
    CheckReads (lenCall prog [e] (typeArgs prog [e]) reading) s
      (ScalarTypedAs prog (Strict s) s.vars (.call "len" [e])) := by
  by_cases ok : avoids L e = true
  · exact lenOperand fragment builtin unbound scalar (check ok) place other
  · obtain ⟨x, rfl⟩ : ∃ x, e = .place (.var x) := by
      simp only [avoids, avoidsList, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true] at avoid
      rcases avoid with ⟨-, shape⟩ | own
      · match e, shape with
        | .place (.var x), _ => exact ⟨x, rfl⟩
      · exact absurd own ok
    have inL : x ∈ L := by simpa [avoids] using ok
    rw [place _ rfl]
    cases found : s.vars.find? (·.name == x) with
    | none =>
      unfold lenCall
      dsimp only
      apply CheckReads.bind (ScalarCheck.operandTyReads (e := .place (.var x)) rfl)
      intro _ _
      apply CheckReads.bind (P := fun _ => True)
      · unfold rejectMisfit
        split
        · exact CheckReads.rejectAfter _ _
        · exact CheckReads.pure _ trivial
      · intro _ _ c t s' fails
        rw [ScalarCheck.bindError _ (unknownVariable (s := {s with changes := c}) found true)] at fails
        contradiction
    | some v =>
      have mem := List.mem_of_find?_eq_some found
      have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      rcases locals v mem with ⟨access, ⟨out, -⟩ | ⟨-, u, list, -⟩⟩
      · exact absurd (name ▸ inL) out
      · exact lenListReads mode fragment.1 builtin unbound found access list

/-- Checking a call in a program of scalar functions, from a frame of
scalar variables, with scalar arguments whose own checks read the state,
reads the state, however the call's value is used. Success finds the
function that the call runs, which no variable hides, one argument of its
parameter's type for each parameter, and types the call at the
function's result type. -/
theorem checkedCallOperand {prog : Program} {s : Check.State} {f : Name} {args : List Expr}
    {L : List Name} (mode : ScalarMode s) (fragment : ListFunctions prog)
    (locals : LocalVars L s.vars) (lenFree : L = [] ∨ findCallee prog "len" = none)
    (scalar : scalarExpr (.call f args) = true) (avoid : avoids L (.call f args) = true)
    (argChecks : ∀ a ∈ args, avoids L a = true → ∀ ref,
      CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (asRef late : Bool) (target : Option Place) (arg : Bool) :
    CheckReads (checkExprAs prog asRef (.call f args) late target arg) s
      (ScalarTypedAs prog (Strict s) s.vars (.call f args)) := by
  have scalarArgsAll : ∀ a ∈ args, scalarExpr a = true := fun a mem =>
    scalarArgs_mem (scalarCall_args scalar) mem
  have argsAvoid : ∀ fd, findCallee prog f = some fd → ∀ a ∈ args, avoids L a = true := by
    intro fd found a mem
    simp only [avoids, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at avoid
    rcases avoid with ⟨rfl, shape⟩ | all
    · match args, shape, mem with
      | [.place (.var x)], _, mem =>
        rw [List.mem_singleton] at mem
        subst mem
        cases lenFree with
        | inl nil => simp [avoids, nil]
        | inr none => rw [none] at found; contradiction
    · rw [avoidsList_eq_all, List.all_eq_true] at all
      exact all a mem
  have inner : ∀ fd, ScalarCallee prog f fd →
      CheckReads (do
        if let some err := arityMisfit .call f fd.params.length args.length then throw err
        Check.copyLast (checkArgs prog .call f .call fd.params args fd.params.length args.length)) s
      (fun ks => args.length = fd.params.length ∧
        (∀ a prm, (a, prm) ∈ args.zip fd.params → ScalarTypedAs prog (Strict s) s.vars a prm.ty) ∧
        ks.map Prod.fst = args.map ScalarCheck.scalarPlaces ∧
        (∀ a prm, (a, prm) ∈ args.zip fd.params → prm.conv = .mutable → ∃ x, a = .place (.var x))) := by
    intro fd callee
    split
    · exact CheckReads.fail _
    · exact CheckReads.copyLast (ScalarCheck.scalarArguments fragment .call f .call _ _ fd.params
        args callee.params scalarArgsAll fun a mem => argChecks a mem (argsAvoid fd callee.found a mem))
  rw [checkExprAs.eq_def]
  dsimp only
  split
  all_goals (try (apply CheckReads.bind (typeFirstReads _ _ _ _ s); intro _ _))
  all_goals
    apply CheckReads.bind (requireInPlaceReads _ _ s)
    intro _ _
    apply CheckReads.bind (rejectCalledVar_unbound prog f _ fun v mem => locals.ty mem)
    intro _ unbound
    split
    · rename_i sig hsig
      obtain ⟨fd, callee, rfl⟩ := fragment.signature hsig
      have result : ValueTy fd.result := by
        rcases fragment.result callee.mem with h | h | h <;> simp [ValueTy, h]
      simp only [funSig, findStruct_nil callee.noStructs, Option.isSome_none, Bool.false_eq_true, ite_false]
      apply CheckReads.bind (ScalarCheck.scalarLocationArgs fragment (fun v mem => (locals v mem).1)
        fd.params _ callee.params scalarArgsAll)
      rintro _ rfl
      unfold callOrder
      simp only [bind_assoc]
      apply CheckReads.bind (CheckReads.typedFirst _ (inner fd callee))
      rintro ks ⟨arity, typed, hks, places⟩
      apply CheckReads.bind (ScalarCheck.exclusiveMut s _)
      intro _ exclusive
      simp only [pure_bind, finishCall, recheckArgs, bind_assoc, lateGetter_nil fragment.1,
        Bool.and_false, finishGetterLoads,
        ScalarCheck.scalarGettersCleanup prog (scalarCall_args scalar), Bool.false_eq_true,
        ite_false, pure_bind]
      apply CheckReads.bind (scalarRecheckLocs mode locals _ scalarArgsAll
        (argsAvoid fd callee.found) _ hks)
      intro _ _
      apply CheckReads.bind (scalarRecheckLiterals prog s _ _ scalarArgsAll)
      intro _ _
      apply CheckReads.bind (ScalarCheck.scalarChangedArgs fragment fd.params _ callee.params scalarArgsAll)
      rintro _ rfl
      apply CheckReads.bind (CheckReads.forIn_unit _ _ fun q mem => ?_)
      rotate_left
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp mem
        exact CheckReads.bind (ScalarCheck.changePlaceReads prog s x fun v mem => (locals v mem).1)
          fun _ _ => CheckReads.pure _ trivial
      intro _ _
      simp only [instCall, refResult, callee.origin, Option.isSome_none,
        Bool.false_and, Bool.false_eq_true, ite_false]
      apply CheckReads.bind (P := fun _ => True)
      · apply CheckReads.bindGet
        intro c
        dsimp only
        rcases mode.phase with phase | phase <;> simp only [phase] <;> exact CheckReads.pure _ trivial
      · intro _ _
        exact CheckReads.pure _ (.call callee unbound result arity typed places exclusive)
    · rename_i err hsig
      split
      · first
          | (next e _ heq =>
              injection heq with h1 h2
              subst h1 h2
              exact lenAnyOperand mode fragment locals (callSig_error fragment.1 hsig) unbound (scalarArgsAll _ (.head _)) avoid
                (argChecks _ (.head _)) (fun _ h => by cases h; simp [checkExprAs, usePlace])
                fun h => absurd rfl (h _))
          | (next e _ _ =>
              apply lenAnyOperand mode fragment locals (callSig_error fragment.1 hsig) unbound (scalarArgsAll _ (.head _)) avoid
                (argChecks _ (.head _))
              all_goals cases e <;> first
                | (intro _ h; cases h <;> simp [checkExprAs, usePlace]; done)
                | (intro h; exact absurd rfl (h _))
                | (intros; rfl)
                | (have := scalarArgsAll _ (.head _); simp [scalarExpr] at this))
      · simp only [lenCall]; exact CheckReads.rejectAfter _ _
      · exact CheckReads.rejectAfter _ _
      · exact CheckReads.fail _

end MojoGrimoire.Soundness
