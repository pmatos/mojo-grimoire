import MojoGrimoire.Soundness.ScalarArgCheck
import MojoGrimoire.Check.ElementRead

/-!
Validating one argument of a call to a function with scalar and struct
parameters, or of a construction, by its form, in a program of the
fragment. A variable is passed by value to a `read` or `var` scalar
parameter, and as itself to a `mut` one, when it may change. A field read of a struct
parameter is typed by the struct declarations, and rejected when passed
`mut` because a `read` parameter cannot change. During construction the
grammar rules out passing a field to a mutable parameter directly. An element of a list variable is
read by reference for a `read` parameter and copied for a `var` one, and
the fragment passes none `mut`. Any other argument, a literal, a
call, a construction or an operator, is passed by value, or located
nowhere when its parameter takes it by reference; passed `mut`, it is
rejected.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarCheck

/-- An argument of the fragment that is neither a place nor a literal list
is checked as an operand passed to its parameter, as the check of any
expression is. -/
theorem checkArg_expr {prog : Program} {P : List (Name × Ty)} {b : Expr} (h : opArg prog P b = true)
    (notPlace : ∀ p, b ≠ .place p) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) :
    ∃ transfer, checkArg prog fit callee prm load b =
      passExprArg prog fit callee prm b (checkExprAs prog · b) transfer := by
  have notList : ∀ t es, b ≠ .list t es := fun t es eq => by subst eq; simp [opArg, opExpr] at h
  have notTransfer : ∀ p, b ≠ .transfer p := fun p eq => by subst eq; simp [opArg, opExpr] at h
  refine ⟨pure (), ?_⟩
  rw [Check.checkArg_operand prog fit callee prm load notPlace notList notTransfer]
  simp only [scalarExprModes h]

/-- An argument of the fragment that is no place cannot be passed to a
`mut` parameter: the check rejects it. -/
theorem notPlaceMut {prog : Program} {P : List (Name × Ty)} {s : Check.State} {b : Expr} {prm : Param}
    (fragment : OpFunctions prog) (h : opArg prog P b = true) (isMut : prm.conv = .mutable) (notPlace : ∀ p, b ≠ .place p) (fit : Fit) (callee : Name)
    (load : ArgLoad) :
    CheckReads (checkArg prog fit callee prm load b) s (fun _ => False) := by
  have byRef : passedByValue prog prm = false := Check.passedByValue_mutable prog isMut
  have located : CheckReads (locOf prog b) s (fun r => r = none ∨ r = some ([], false)) := by
    rw [Check.locOf_eq]
    exact ScalarCheck.scalarLocOfGet fragment h notPlace _
  obtain ⟨transfer, eq⟩ := checkArg_expr h notPlace fit callee prm load
  rw [eq]
  rcases opArg_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨p, rfl⟩ | ⟨_, _, rfl, _⟩ |
    ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _, _⟩
  case inr.inr.inl => exact absurd rfl (notPlace p)
  all_goals
    rw [Check.passExprArg_eq]
    simp only [isMut, byRef, Bool.false_and, Bool.false_eq_true, ite_false, beq_self_eq_true]
    apply CheckReads.bind located
    rintro _ (rfl | rfl)
    · exact CheckReads.afterAny fun _ _ => CheckReads.fail _
    · exact CheckReads.afterAny fun _ _ => by
        simp only [Bool.not_false, Bool.and_true, ite_true]
        exact CheckReads.bind (CheckReads.fail (post := fun _ => False) _) fun _ f => f.elim

/-- An argument of the fragment that is no place, passed to a parameter
that does not take it `mut`, is typed at the parameter's type and read
from no place: it is passed by value, or located nowhere. -/
theorem nonPlaceArgument {prog : Program} {P : List (Name × Ty)} {s : Check.State} {b : Expr} {prm : Param}
    (fragment : OpFunctions prog) (h : opArg prog P b = true) (notPlace : ∀ p, b ≠ .place p)
    (conv : prm.conv = .read ∨ prm.conv = .owned) (fit : Fit) (callee : Name) (load : ArgLoad)
    (value : ∀ ref, CheckReads (checkExprAs prog ref b) s (ScalarTypedAs prog (Strict s) s.vars b)) :
    CheckReads (checkArg prog fit callee prm load b) s
      (fun l => ScalarTypedAs prog (Strict s) s.vars b prm.ty ∧ l.1 = scalarPlaces b) := by
  have noPlaces : scalarPlaces b = [] := by cases b <;> first | rfl | exact absurd rfl (notPlace _)
  have located : CheckReads (locOf prog b) s (fun r => r = none ∨ r = some ([], false)) := by
    rw [Check.locOf_eq]
    exact ScalarCheck.scalarLocOfGet fragment h notPlace _
  have notMutB : (prm.conv == .mutable) = false := by rcases conv with c | c <;> simp [c]
  have notOut : (prm.conv == .out) = false := by rcases conv with c | c <;> simp [c]
  have none : CheckReads (do
      resultCopyLast b fit prm.ty (checkExprAs prog · b) (returnsRef prog b)
      let k ← mark
      pure (← lateLocs prog b, k)) s
      (fun l => ScalarTypedAs prog (Strict s) s.vars b prm.ty ∧ l.1 = scalarPlaces b) := by
    apply CheckReads.bind (resultCopyRetry fit prm.ty (checkExprAs prog · b) _ (value false) fun _ h => h.noConv _)
    intro _ typed
    apply CheckReads.bind (markReads s)
    intro k _
    rw [scalarLateLocs fragment h, pure_bind]
    exact CheckReads.pure _ ⟨typed, rfl⟩
  have some : CheckReads (do
      let t ← checkExprAs prog true b
      expectArg fit prm.ty t
      let k ← mark
      pure (([] : List Place), k)) s
      (fun l => ScalarTypedAs prog (Strict s) s.vars b prm.ty ∧ l.1 = scalarPlaces b) := by
    apply CheckReads.bind (value true)
    intro t typed
    apply CheckReads.bind (expectSame fit prm.ty t (typed.noConv _))
    rintro _ rfl
    apply CheckReads.bind (markReads s)
    intro k _
    exact CheckReads.pure _ ⟨typed, noPlaces.symm⟩
  obtain ⟨transfer, eq⟩ := checkArg_expr h notPlace fit callee prm load
  rw [eq]
  rcases opArg_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨p, rfl⟩ | ⟨_, _, rfl, _⟩ |
    ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _, _⟩
  case inr.inr.inl => exact absurd rfl (notPlace p)
  all_goals
    rw [Check.passExprArg_eq]
    by_cases byValue : passedByValue prog prm = true
    · simp only [notOut, notMutB, byValue, Bool.false_and, Bool.false_eq_true, ite_false, ite_true,
        pure_bind]
      exact none
    · simp only [notOut, notMutB, byValue, Bool.false_and, Bool.false_eq_true, ite_false]
      apply CheckReads.bind located
      rintro _ (rfl | rfl)
      · exact none
      · simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using some

/-- A field of a read-only parameter cannot be passed `mut`. -/
theorem mutableFieldArgument {prog : Program} {P : List (Name × Ty)} {s : Check.State}
    {q : Place} {f : Name} {prm : Param} (root : ReadOnlyRoot P s.vars (.place (.field q f)))
    (h : fieldRead prog P (.field q f) = true) (conv : prm.conv = .mutable)
    (fit : Fit) (callee : Name) (load : ArgLoad) :
    CheckReads (checkArg prog fit callee prm load (.place (.field q f))) s (fun _ => False) := by
  obtain ⟨x, -, -, steps, -, path, -⟩ := fieldRead_parts h
  rw [Check.checkArg_place]
  simp only [Check.intElemBool_field, pure_bind, Bool.false_eq_true, ite_false]
  apply CheckReads.bind (checkIndicesFields prog s path)
  intro _ _
  simp only [conv, Check.passPlace_mutable, bind_assoc]
  apply CheckReads.bind (fieldTyped (Strict s) root h true)
  intro t _
  exact CheckReads.bind (fieldNotMutable root h fit) fun _ f => f.elim

/-- A successful mutability check reads the state and shows that the
root variable of the place may change. -/
theorem requireMutableReads (p : Place) (fit : Fit) (s : Check.State) :
    CheckReads (requireMutable p fit) s
      (fun _ => ∀ v, s.vars.find? (·.name == (splitPlace p).1) = some v → v.access.canChange = true) := by
  unfold requireMutable
  apply CheckReads.bind (lookupFound _ s)
  intro v found
  split
  · rename_i ok
    refine CheckReads.pure _ fun w seen => ?_
    have same : v = w := Option.some.inj (found.symm.trans seen)
    subst same
    exact (Bool.and_eq_true_iff.mp ok).1
  · exact CheckReads.fail _

/-- Checking an argument of the fragment passed to a scalar or a struct
parameter reads the state, types the argument at the parameter's type,
and gives the places it is read from once every argument is evaluated.
The argument of a `mut` parameter is a variable. -/
theorem scalarArgument {prog : Program} {P : List (Name × Ty)} {s : Check.State} {b : Expr}
    {prm : Param} (fragment : OpFunctions prog) (h : opArg prog P b = true)
    (mutableField : prm.conv = .mutable → ∀ q f, b = .place (.field q f) → ReadOnlyRoot P s.vars b)
    (param : ArgParam prog prm) (fit : Fit) (callee : Name) (load : ArgLoad)
    (noElemMut : prm.conv = .mutable → ∀ p i, b ≠ .place (.index p i))
    (value : ∀ ref, CheckReads (checkExprAs prog ref b) s (ScalarTypedAs prog (Strict s) s.vars b)) :
    CheckReads (checkArg prog fit callee prm load b) s
      (fun l => ScalarTypedAs prog (Strict s) s.vars b prm.ty ∧ l.1 = scalarPlaces b ∧
        (prm.conv = .mutable → ∃ x, b = .place (.var x)) ∧ MutArgChangeable s.vars b prm) := by
  have conv := param.1
  by_cases isPlace : ∃ p, b = .place p
  · obtain ⟨p, rfl⟩ := isPlace
    rcases conv with c | c | c
    · obtain ⟨conv, x, t⟩ := prm
      dsimp only at c
      subst conv
      rw [Check.checkArg_readPlace]
      apply CheckReads.bind (value true)
      intro w typed
      apply CheckReads.bind (expectSame fit t w (typed.noConv _))
      rintro _ rfl
      exact CheckReads.bind (markReads s) fun _ _ =>
        CheckReads.pure _ ⟨typed, rfl, (fun m => nomatch m), fun m => nomatch m⟩
    · obtain ⟨conv, x, t⟩ := prm
      dsimp only at c
      subst conv
      rw [Check.checkArg_ownedPlace]
      apply CheckReads.bind (value false)
      intro w typed
      simp only [expectCopyArg, typed.noConv, Bool.false_and, Bool.false_eq_true, ite_false]
      apply CheckReads.bind (expectSame fit t w (typed.noConv _))
      rintro _ rfl
      exact CheckReads.bind (markReads s) fun _ _ =>
        CheckReads.pure _ ⟨typed, rfl, (fun m => nomatch m), fun m => nomatch m⟩
    cases p with
    | var x =>
      rw [Check.checkArg_place]
      simp only [indicesOf_var, pure_bind, c, Check.passPlace_mutable,
        Check.intElemBool_var, Bool.false_eq_true, ite_false, bind_assoc]
      have read := value true
      rw [scalarCheckVariableRead] at read
      apply CheckReads.bind read
      intro t typed
      apply CheckReads.bind (requireMutableReads (.var x) fit s)
      intro _ change
      apply CheckReads.bind (expectSame fit prm.ty t (typed.noConv _))
      rintro _ rfl
      apply CheckReads.bind (markReads s)
      intro k _
      exact CheckReads.pure _ ⟨typed, rfl, fun _ => ⟨x, rfl⟩, fun _ y eq => by cases eq; exact change⟩
    | field q f =>
      have field : fieldRead prog P (.field q f) = true := by simpa [opArg, opExpr] using h
      exact (mutableFieldArgument (mutableField c q f rfl) field c fit callee load).weaken fun _ never => never.elim
    | index q i => exact (noElemMut c q i rfl).elim
    | transferred q => simp [opArg, opExpr, fieldRead] at h
  · have notPlace : ∀ p, b ≠ .place p := fun p e => isPlace ⟨p, e⟩
    by_cases isMut : prm.conv = .mutable
    · exact (notPlaceMut fragment h isMut notPlace fit callee load).weaken
        fun _ f => f.elim
    · have conv' : prm.conv = .read ∨ prm.conv = .owned := by
        rcases conv with c | c | c
        · exact .inl c
        · exact .inr c
        · exact absurd c isMut
      exact (nonPlaceArgument fragment h notPlace conv' fit callee load value).weaken
        fun _ ⟨typed, hl⟩ => ⟨typed, hl, fun m => absurd m isMut, fun m => absurd m isMut⟩

/-- Checking a list lifts the typing judgment for each argument to the
entire call, preserving the order of its read places. -/
theorem checkedPlaces {prog : Program} {s : Check.State}
    (accept : Expr → Param → Prop) (fit : Fit) (callee : Name) (load : ArgLoad) (n m : Nat) :
    ∀ (params : List Param) (args : List Expr),
      (∀ a ∈ args, ∀ inner pre early post, a ≠ .withDrops inner pre early post) →
      (∀ a prm, (a, prm) ∈ args.zip params →
        CheckReads (checkArg prog fit callee prm load a) s (fun l => accept a prm ∧ l.1 = scalarPlaces a)) →
      CheckReads (checkArgs prog fit callee load params args n m) s (fun ls =>
        args.length = params.length ∧ (∀ a prm, (a, prm) ∈ args.zip params → accept a prm) ∧
        ls.map Prod.fst = args.map scalarPlaces)
  | [], [], _, _ => by
    rw [checkArgs_nil]
    exact CheckReads.pure _ ⟨rfl, by simp, rfl⟩
  | [], _ :: _, _, _ | _ :: _, [], _, _ => by
    first | rw [checkArgs_short] | rw [checkArgs_long]
    exact CheckReads.fail _
  | prm :: prms, a :: rest, bare, each => by
    rw [checkArgs_cons, argChecked_other (load := load) (bare _ (.head _))]
    apply CheckReads.bind ((each a prm (by simp)).agrees (checkArg_agrees _ _ _ _ _ _ _))
    rintro l ⟨typed, hl⟩
    apply CheckReads.bind (checkedPlaces accept fit callee load n m prms rest
      (fun b mem => bare b (.tail _ mem)) (fun b q mem => each b q (by simp [mem])))
    rintro ls ⟨length, typedRest, hls⟩
    refine CheckReads.pure _ ⟨by simp [length], fun b q mem => ?_, by simp [hl, hls]⟩
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | mem
    · exact typed
    · exact typedRest b q mem

/-- In calls restricted to mutable variables, collect their permissions
alongside the typing judgment. -/
theorem checkedArguments {prog : Program} {s : Check.State}
    (accept : Expr → Param → Prop) (fit : Fit) (callee : Name) (load : ArgLoad) (n m : Nat) :
    ∀ (params : List Param) (args : List Expr),
      (∀ a ∈ args, ∀ inner pre early post, a ≠ .withDrops inner pre early post) →
      (∀ a prm, (a, prm) ∈ args.zip params →
        CheckReads (checkArg prog fit callee prm load a) s (fun l =>
          accept a prm ∧ l.1 = scalarPlaces a ∧
          (prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧ MutArgChangeable s.vars a prm)) →
      CheckReads (checkArgs prog fit callee load params args n m) s (fun ls =>
        args.length = params.length ∧
        (∀ a prm, (a, prm) ∈ args.zip params → accept a prm) ∧
        ls.map Prod.fst = args.map scalarPlaces ∧
        (∀ a prm, (a, prm) ∈ args.zip params → prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧
        ∀ a prm, (a, prm) ∈ args.zip params → MutArgChangeable s.vars a prm) := by
  intro params args bare each
  have check := checkedPlaces (prog := prog) (s := s)
    (fun a prm => accept a prm ∧ (prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧ MutArgChangeable s.vars a prm)
    fit callee load n m params args bare fun a p mem =>
      (each a p mem).weaken fun _ ⟨typed, read, change⟩ => ⟨⟨typed, change⟩, read⟩
  exact check.weaken fun _ ⟨len, typed, locs⟩ =>
    ⟨len, fun a p h => (typed a p h).1, locs, fun a p h => (typed a p h).2.1, fun a p h => (typed a p h).2.2⟩

/-- Checking the arguments of a call against scalar and struct
parameters, in order, reads the state, finds one argument for each
parameter, types each at its parameter's type, and gives the places each
is read from. -/
theorem scalarArguments {prog : Program} {L R : List Name} {P : List (Name × Ty)} {s : Check.State}
    (fragment : OpFunctions prog) (locals : LocalVars L R P s.vars)
    (fit : Fit) (callee : Name) (load : ArgLoad) (n m : Nat) :
    ∀ (params : List Param) (args : List Expr),
      (∀ prm ∈ params, ArgParam prog prm) →
      (∀ a ∈ args, opArg prog P a = true) →
      NoMutableElement args params →
      (∀ a ∈ args, ∀ ref, CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a)) →
      CheckReads (checkArgs prog fit callee load params args n m) s (fun ls =>
        args.length = params.length ∧
        (∀ a prm, (a, prm) ∈ args.zip params → ScalarTypedAs prog (Strict s) s.vars a prm.ty) ∧
        ls.map Prod.fst = args.map scalarPlaces ∧
        (∀ a prm, (a, prm) ∈ args.zip params → prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧
        ∀ a prm, (a, prm) ∈ args.zip params → MutArgChangeable s.vars a prm)
  := by
  intro params args paramsOk fields noElemMut value
  apply checkedArguments (fun a prm => ScalarTypedAs prog (Strict s) s.vars a prm.ty)
  · rintro a mem inner pre early post rfl
    simpa [opArg, opExpr] using fields _ mem
  · intro a prm mem
    have ha := (List.of_mem_zip mem).1
    exact scalarArgument fragment (fields _ ha) (fun _ _ _ _ => locals.readOnlyRoot)
      (paramsOk _ (List.of_mem_zip mem).2) fit callee load (noElemMut _ _ mem) (value _ ha)

end ScalarCheck

end MojoGrimoire.Soundness
