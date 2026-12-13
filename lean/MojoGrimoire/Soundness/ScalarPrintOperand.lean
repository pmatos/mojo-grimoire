import MojoGrimoire.Soundness.CheckerReads
import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarTyping
import MojoGrimoire.Soundness.ScalarArgCheck
import MojoGrimoire.Soundness.StructCallCheck
import MojoGrimoire.Soundness.StructElab
import MojoGrimoire.Check.PrintCases
import MojoGrimoire.Soundness.ScalarPrintPlaces

/-!
Validating `print` used as a value, in a program of the fragment: each of
its arguments is checked and marked, and its places and literals rechecked,
which reads the state; success types each argument at a printable scalar and
the call at `None`. The types it builds for the arguments are as many as the
arguments, and each is an `Int` or a `Bool`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A printable value typed in a program of the fragment is an `Int` or a
`Bool`. String literals in print statements are separate from typed values. -/
theorem printable_scalar {prog : Program} {strict : Prop} {vars : List VarState} {a : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict vars a t) (pr : printable t = true) :
    t = .int ∨ t = .bool := by
  rcases typed.valueOrStruct with (rfl | rfl | rfl) | ⟨S, rfl⟩ <;> simp_all [Check.printable]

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
      rw [Check.printArg_value prog notStr notWrapped]
      split
      · exact CheckReads.fail _
      rw [ScalarCheck.scalarExprModes fields true true none false]
      apply CheckReads.bind (check true)
      intro t ht
      split
      · exact CheckReads.pure _ ⟨t, ht, printable_scalar ht ‹_›⟩
      · exact CheckReads.fail _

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
    rw [printArgs.eq_2]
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
    {L R : List Name} (fragment : OpFunctions prog)
    (free : structFree prog "print" = true) (builtin : findCallee prog "print" = none)
    (h : opArg prog P (.call "print" args) = true) (avoid : opListUses prog L R (.call "print" args) = true)
    (unbound : s.vars.find? (·.name == "print") = none)
    (argChecks : ∀ a ∈ args, opListUses prog L R a = true → ∀ ref,
      CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a)) :
    CheckReads (do
      let ks ← deferMatch? (some fun _ => pure ()) (ownArgs prog args) (printArgs prog args)
      recheckPlaces prog args ks
      recheckLiterals prog args ks
      checkPrintMoves prog args
      let _ ← finishGetterLoads prog args .getters .noneType
      args.forM (checkPrintLiteralDrops prog)
      pure .noneType) s
      (ScalarTypedAs prog (Strict s) s.vars (.call "print" args)) := by
  obtain ⟨-, fields, -⟩ := opArg_call h
  have fieldsAll : ∀ a ∈ args, opArg prog P a = true := by
    simpa [borrowParams, findStruct_free free, builtin, opActuals_nil, opArgs_eq_all, List.all_eq_true] using fields
  have eachAvoid : ∀ a ∈ args, opListUses prog L R a = true := by
    rcases opListUses_call avoid with len | ⟨-, all⟩
    · simp [opBuiltinLen] at len
    · exact all
  have prep := printArgsReads (P := P) args fieldsAll
    (fun a mem ref => argChecks a mem (eachAvoid a mem) ref)
  apply CheckReads.bind (prep.agrees (deferMatch?_agrees _ _ _))
  intro ks typed
  have printed : ∀ a ∈ args, opArg prog P a = true ∨ ∃ text, a = .str text :=
    fun a mem => .inl (fieldsAll a mem)
  apply CheckReads.bind (ScalarStmtCheck.printRecheck fragment args ks printed)
  intro _ _
  rw [ScalarStmtCheck.printLiterals prog args ks printed, ScalarStmtCheck.printMoves prog args printed,
    Check.finishGetterLoads_clean prog _ _ (ScalarStmtCheck.printGettersCleanup prog args printed),
    ScalarStmtCheck.printDrops prog args printed]
  simp only [pure_bind]
  exact CheckReads.pure _ (.print free builtin unbound
    (by simpa using printTypes_length args typed) (printTypes_typed args typed)
    (printTypes_scalar args typed))

end MojoGrimoire.Soundness
