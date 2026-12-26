import MojoGrimoireProofs.Soundness.CheckerReads
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Soundness.StructCallCheck
import MojoGrimoireProofs.Soundness.StructElab
import MojoGrimoireProofs.Soundness.ArgumentReads
import MojoGrimoireProofs.Check.PrintCases
import MojoGrimoireProofs.Soundness.ScalarPrintPlaces

/-!
Validating `print` used as a value, in a program of the fragment: each of
its arguments is checked and marked, and its places and literals rechecked,
which reads the state; success types each argument at a printable scalar and
the call at `None`. The types it builds for the arguments are as many as the
arguments, and each is an `Int` or a `Bool`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Outside the instantiation of a function, its events are not recorded. -/
theorem instRecordReads {s : Check.State} (phase : s.phase = .flow ∨ s.phase = .type) (e : InstEvent) :
    CheckReads (instRecord e) s (fun _ => True) := by
  unfold instRecord
  apply CheckReads.bind (CheckReads.get s)
  intro st same
  have other : (st.phase == .inst) = false := by
    rw [same]
    rcases phase with h | h <;> simp only [h] <;> rfl
  simp only [other, Bool.false_eq_true, ite_false]
  exact CheckReads.pure _ trivial

/-- A print records its calls of C functions only in the instantiation of a
function. -/
theorem recordPrintReads {s : Check.State} (phase : s.phase = .flow ∨ s.phase = .type) :
    CheckReads recordPrint s (fun _ => True) := by
  unfold recordPrint
  generalize writingCalls = events
  induction events with
  | nil => exact CheckReads.pure _ trivial
  | cons e es ih =>
    rw [List.forM]
    exact CheckReads.bind (instRecordReads phase e) fun _ _ => ih

/-- A struct that the fragment constructs cannot be printed. -/
theorem constructs_notPrintable {prog : Program} {S : Name} (h : constructs prog S = true) :
    printable prog (.struct S) = false := by
  simp only [constructs, Bool.and_eq_true, Option.any_eq_true, Bool.not_eq_true'] at h
  obtain ⟨-, sd, -, ⟨-, unwritable, -⟩, -⟩ := h
  exact unwritable

/-- A struct that the fragment constructs is no range of the standard
library. -/
theorem constructs_notRange {prog : Program} {S : Name} (h : constructs prog S = true) :
    rangeType? (.struct S) = none := by
  simp only [constructs, Bool.and_eq_true, Option.any_eq_true, Bool.not_eq_true'] at h
  obtain ⟨-, sd, -, ⟨-, -, own⟩, -⟩ := h
  simp only [ownMembers, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at own
  simp_all

/-- The only value of the fragment's expressions that has a length is an `Int`. -/
theorem lenMisfit_typed {prog : Program} {strict : Prop} {vars : List VarState} {a : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict vars a t) : lenMisfit t = none → t = .int := by
  rcases typed.valueOrStruct with (rfl | rfl | rfl) | ⟨S, rfl⟩
  · exact fun _ => rfl
  · simp +decide
  · simp +decide
  · have notRange : rangeType? (.struct S) = none := by
      cases a with
      | call f args =>
        generalize same : Ty.struct S = t at typed
        cases typed with
        | construct _ cons => cases same; exact constructs_notRange cons
        | initializer _ cons => cases same; exact constructs_notRange cons
        | call _ _ result => rw [← same] at result; rcases result with r | r | r <;> cases r
        | _ => cases same
      | _ => rcases typed.valueTy (fun _ _ eq => by cases eq) with r | r | r <;> cases r
    unfold lenMisfit
    split <;> simp_all

/-- A printable value typed in a program of the fragment is an `Int` or a
`Bool`. String literals in print statements are separate from typed values. -/
theorem printable_scalar {prog : Program} {strict : Prop} {vars : List VarState} {a : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict vars a t) (pr : printable prog t = true) :
    t = .int ∨ t = .bool := by
  have none : printable prog .noneType = false := by simp [printable]
  rcases typed.valueOrStruct with (rfl | rfl | rfl) | ⟨S, rfl⟩
  · exact .inl rfl
  · exact .inr rfl
  · rw [none] at pr; cases pr
  · exfalso
    cases a with
    | call f args =>
      generalize same : Ty.struct S = t at typed
      cases typed with
      | construct _ cons => cases same; rw [constructs_notPrintable cons] at pr; cases pr
      | initializer _ cons => cases same; rw [constructs_notPrintable cons] at pr; cases pr
      | call _ _ result => rw [← same] at result; rcases result with r | r | r <;> cases r
      | _ => cases same
    | _ => rcases typed.valueTy (fun _ _ eq => by cases eq) with r | r | r <;> cases r

/-- The types that a check of `print` arguments gave each of them, when
each check gives one and a printable type. -/
noncomputable def printTypes {prog : Program} {strict : Prop} {vars : List VarState} :
    (args : List Expr) → (∀ a, a ∈ args → ∃ t, ScalarTypedAs prog strict vars a t ∧
      (t = .int ∨ t = .bool)) → List Ty
  | [], _ => []
  | a :: rest, typed =>
    (typed a (.head _)).choose :: printTypes rest fun b mem => typed b (.tail _ mem)

/-- The types of `printTypes` are as many as the arguments. -/
theorem printTypes_length {prog : Program} {strict : Prop} {vars : List VarState} (args : List Expr)
    (typed : ∀ a, a ∈ args → ∃ t, ScalarTypedAs prog strict vars a t ∧ (t = .int ∨ t = .bool)) :
    (printTypes args typed).length = args.length := by
  induction args with
  | nil => rw [printTypes.eq_def]; dsimp only; rfl
  | cons a rest ih => rw [printTypes.eq_def]; dsimp only; simp [ih]

/-- Each argument is typed at the type that `printTypes` puts beside it. -/
theorem printTypes_typed {prog : Program} {strict : Prop} {vars : List VarState} (args : List Expr)
    (typed : ∀ a, a ∈ args → ∃ t, ScalarTypedAs prog strict vars a t ∧ (t = .int ∨ t = .bool)) :
    ∀ a t, (a, t) ∈ args.zip (printTypes args typed) → ScalarTypedAs prog strict vars a t := by
  induction args with
  | nil => intro a t mem; rw [printTypes.eq_def] at mem; dsimp only at mem; cases mem
  | cons a rest ih =>
    intro x t mem
    rw [printTypes.eq_def] at mem; dsimp only at mem
    simp only [List.zip_cons_cons, List.mem_cons] at mem
    rcases mem with ⟨rfl, rfl⟩ | mem
    · exact ((typed a (.head _)).choose_spec).1
    · exact ih (fun b mem => typed b (.tail _ mem)) x t mem

/-- The type `printTypes` puts beside each argument of the fragment is an
`Int` or a `Bool`. -/
theorem printTypes_scalar {prog : Program} {strict : Prop} {vars : List VarState} (args : List Expr)
    (typed : ∀ a, a ∈ args → ∃ t, ScalarTypedAs prog strict vars a t ∧ (t = .int ∨ t = .bool)) :
    ∀ t ∈ printTypes args typed, t = .int ∨ t = .bool := by
  induction args with
  | nil => intro t mem; rw [printTypes.eq_def] at mem; dsimp only at mem; cases mem
  | cons a rest ih =>
    intro t mem
    rw [printTypes.eq_def] at mem; dsimp only at mem
    simp only [List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ((typed a (.head _)).choose_spec).2
    · exact ih (fun b mem => typed b (.tail _ mem)) t mem

/-- An `Int` or a `Bool` calls no writer of a struct. -/
theorem checkWriters_scalar (prog : Program) {t : Ty} (scalar : t = .int ∨ t = .bool) : checkWriters prog t = pure () := by
  rcases scalar with rfl | rfl <;> rfl

/-- An argument of the fragment that `print` writes is a printable scalar. -/
theorem writableReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {a : Expr} {value : CheckM Ty}
    (fields : opArg prog P a = true) (check : CheckReads value s (ScalarTypedAs prog (Strict s) s.vars a)) :
    CheckReads (writableArg prog false a value) s
      (fun _ => ∃ t, ScalarTypedAs prog (Strict s) s.vars a t ∧ (t = .int ∨ t = .bool)) := by
  have resolved : unresolvedPrint a = false := by
    have forms := ScalarCheck.opArg_forms fields
    cases a with
    | withDrops inner pre early post => exact absurd rfl (forms.2.2.2.2.1 _ _ _ _)
    | list t es => exact absurd rfl (forms.2.2.1 _ _)
    | _ => rw [unresolvedPrint] <;> (intros; contradiction)
  unfold writableArg
  simp only [resolved, Bool.false_eq_true, ite_false, Bool.false_and]
  have probe : Check.CallInput.ReadOnly (noneValue a) := by
    unfold noneValue
    split
    · exact Check.CallInput.Preserves.pure _
    · exact Check.CallInput.Preserves.get.bind fun _ => Check.CallInput.Preserves.pure _
    · exact Check.CallInput.Preserves.pure _
  apply CheckReads.bind (CheckReads.ofReadOnly probe s)
  intro _ _
  apply CheckReads.bind check
  intro t ht
  split
  · next pr =>
    have scalar := printable_scalar ht (by simpa using pr)
    rw [checkWriters_scalar prog scalar]
    exact CheckReads.pure _ ⟨t, ht, scalar⟩
  · exact CheckReads.fail _

/-- Checking an argument of `print` used as a value in a program of the
fragment reads the state, and types it at a printable scalar: a string
literal has no type here, and any other value is read by reference. -/
theorem printArgReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {a : Expr}
    (fields : opArg prog P a = true)
    (check : ∀ ref, CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a)) :
    CheckReads (Check.printArg prog a) s
      (fun _ => ∃ t, ScalarTypedAs prog (Strict s) s.vars a t ∧ (t = .int ∨ t = .bool)) := by
  by_cases hstr : ∃ t, a = .str t
  · obtain ⟨t, rfl⟩ := hstr
    rw [Check.printArg_str]
    rcases opArg_cases fields with ⟨n, h⟩ | ⟨b, h⟩ | ⟨p, h⟩ | ⟨f, args, h, _⟩ |
      ⟨op, a, h, _⟩ | ⟨op, a, b, h, _⟩ <;> cases h
  · by_cases hw : ∃ (t : Ty) (es : List Expr) (pre early post : List Place),
        a = .withDrops (.list t es) pre early post
    · obtain ⟨t, es, pre, early, post, rfl⟩ := hw
      rw [Check.printArg_wrapped]
      simp [opArg, opExpr] at fields
    · have notStr : ∀ t, a ≠ .str t := fun t h => hstr ⟨t, h⟩
      have notWrapped : ∀ t es pre early post, a ≠ .withDrops (.list t es) pre early post :=
        fun t es pre early post h => hw ⟨t, es, pre, early, post, h⟩
      have notFun : ∀ f, a ≠ .funRef f := fun f h => by subst h; simp [opArg, opExpr] at fields
      rw [Check.printArg_value prog notStr notFun notWrapped]
      rw [ScalarCheck.scalarExprModes fields true true none false]
      exact writableReads fields (check true)

/-- Checking, and marking, the arguments of `print` used as a value reads
the state, and types each at a printable scalar. -/
theorem printArgsReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} :
    ∀ (args : List Expr), (∀ a ∈ args, opArg prog P a = true) →
      (∀ a ∈ args, ∀ ref, CheckReads (checkExprAs prog ref a) s
        (ScalarTypedAs prog (Strict s) s.vars a)) →
      CheckReads (printArgs prog args) s (fun _ => ∀ a ∈ args, ∃ t,
        ScalarTypedAs prog (Strict s) s.vars a t ∧ (t = .int ∨ t = .bool))
  | [], _, _ => by rw [printArgs.eq_1]; exact CheckReads.pure _ (by intro a mem; cases mem)
  | a :: rest, fields, check => by
    rw [Check.printArgs_cons prog fun f h => by have := fields a (.head _); subst h; simp [opArg, opExpr] at this]
    apply CheckReads.bind (printArgReads (fields a (.head _))
      (fun ref => check a (.head _) ref))
    intro _ typed
    apply CheckReads.bind (ScalarCheck.markReads s)
    intro _ _
    apply CheckReads.bind (printArgsReads rest (fun b mem => fields b (.tail _ mem))
      (fun b mem ref => check b (.tail _ mem) ref))
    intro _ typedRest
    exact CheckReads.pure _ fun b mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact typed
      · exact typedRest b mem

/-- Checking the arguments of `print` used as a value reads the state: it
types them, checks and marks them, rechecks their places and literals, and
finishes their getter loads. Success types the call at `None`, each
argument at a printable scalar. -/
theorem printValueReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {args : List Expr}
    {L R : List Name} (mode : ScalarMode s)
    (free : structFree prog "print" = true) (builtin : findCallee prog "print" = none)
    (h : opArg prog P (.call "print" args) = true) (avoid : opListUses prog L R (.call "print" args) = true)
    (unbound : s.vars.find? (·.name == "print") = none)
    (argChecks : ∀ a ∈ args, opListUses prog L R a = true → ∀ k ref,
      CheckReads (checkExprAs prog ref a) (booked s k) (ScalarTypedAs prog (Strict s) s.vars a)) :
    CheckReads (checkWriting prog "print" args (ownArgs prog args) (printArgs prog args)) s
      (ScalarTypedAs prog (Strict s) s.vars (.call "print" args)) := by
  obtain ⟨-, fields, -⟩ := opArg_call h
  have fieldsAll : ∀ a ∈ args, opArg prog P a = true := by
    simpa [borrowParams, findStruct_free (opArg_ordinary h) free, builtin, opActuals_nil, opArgs_eq_all, List.all_eq_true] using fields
  have eachAvoid : ∀ a ∈ args, opListUses prog L R a = true := by
    rcases opListUses_call avoid with len | ⟨-, all⟩
    · simp [opBuiltinLen] at len
    · exact all
  have printed : ∀ a ∈ args, opArg prog P a = true ∨ ∃ text, a = .str text :=
    fun a mem => .inl (fieldsAll a mem)
  unfold checkWriting
  apply CheckReads.bind (P := fun _ => ∀ a ∈ args, ∃ t,
    ScalarTypedAs prog (Strict s) s.vars a t ∧ (t = .int ∨ t = .bool))
  · refine CheckReads.operation (CheckReads.deferMatch? _ _ (printArgsReads (P := P) args fieldsAll
      (fun a mem ref => argChecks a mem (eachAvoid a mem) ⟨true, s.deferred.size, s.standing, false⟩ ref))) fun ks typed => ?_
    exact (ScalarStmtCheck.finishTextReads (s := {s with slotFrom := s.deferred.size, owed := false}) printed (fun a mem => .inl (typed a mem))
      (Nat.le_refl _) ks).weaken
      fun _ _ => typed
  · intro _ typed
    apply CheckReads.bind (P := fun _ => True)
    · exact recordPrintReads mode.phase
    intro _ _
    exact CheckReads.pure _ (.print free builtin unbound
      (by simpa using printTypes_length args typed) (printTypes_typed args typed)
      (printTypes_scalar args typed))

end MojoGrimoire.Soundness
