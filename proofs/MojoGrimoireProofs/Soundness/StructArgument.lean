import MojoGrimoireProofs.Soundness.PassedReads
import MojoGrimoireProofs.Soundness.ArgumentReads
import MojoGrimoireProofs.Soundness.ElemOrderReads
import MojoGrimoireProofs.Soundness.ScalarMutCheck
import MojoGrimoireProofs.Check.ElementRead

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

/-- An argument of the fragment that is no place is checked as an operand
passed to its parameter, as the check of any expression is, its error
marked where it is an element of a literal (`ownValue`). -/
theorem checkArg_expr {prog : Program} {P : List (Name × Ty)} {b : Expr} (h : opArg prog P b = true)
    (notPlace : ∀ p, b ≠ .place p) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad)
    (rest : Option (CheckError → CheckM Unit)) :
    checkArg prog fit callee prm load b rest =
      passExprArg prog fit callee prm b
        (fun r => ownValue prog (isElement callee load rest) b r (checkExprAs prog r b)) (pure ())
        (discard (typeArg prog b)) rest := by
  obtain ⟨-, -, notList, notTransfer, noDrops, -⟩ := opArg_forms h
  have same : passedArg prm b = b := by
    unfold passedArg
    split
    · cases b <;> first | rfl | exact absurd rfl (noDrops _ _ _ _)
    · rfl
  rw [Check.checkArg_operand prog fit callee prm load rest notPlace notList notTransfer, same]
  simp only [scalarExprModes h]

/-- An argument of the fragment that is no place cannot be passed to a
`mut` parameter: the check rejects it. -/
theorem notPlaceMut {prog : Program} {P : List (Name × Ty)} {s : Check.State} {b : Expr} {prm : Param}
    (fragment : OpFunctions prog) (h : opArg prog P b = true) (isMut : prm.conv = .mutable) (noView : isView prm.ty = false)
    (notPlace : ∀ p, b ≠ .place p) (fit : Fit) {callee : Name} (ordinary : OrdinaryCallee callee) (load : ArgLoad)
    (rest : Option (CheckError → CheckM Unit))
    (value : ∀ k ref, CheckReads (checkExprAs prog ref b) (booked s k) (ScalarTypedAs prog (Strict s) s.vars b))
    (taken : indexFit fit = false ∨ NotConstruct prog b) :
    CheckReads (checkArg prog fit callee prm load b rest) s (fun _ => False) := by
  obtain ⟨notStr, -, -, -, noDrops, noTemp⟩ := opArg_forms h
  rw [checkArg_expr h notPlace]
  exact passExprMut ordinary fit _ _ rest notStr
    (fun g args eq => (opArg_ordinary (eq ▸ h)).notLate prog) noDrops noTemp isMut noView
    (scalarLocOfGet fragment h notPlace _) (fun _ => typed_fixedIn taken)
    fun b ref => (value ⟨s.slotted, s.slotFrom, b, s.owed⟩ ref).sameOk (ownValue_agrees _ _ _ _ _)

/-- An argument of the fragment that is no place, passed to a parameter
that does not take it `mut`, is typed at the parameter's type. -/
theorem nonPlaceArgument {prog : Program} {P : List (Name × Ty)} {s : Check.State} {b : Expr} {prm : Param}
    (h : opArg prog P b = true) (notPlace : ∀ p, b ≠ .place p)
    (conv : prm.conv = .read ∨ prm.conv = .owned) (noView : isView prm.ty = false) (fit : Fit) {callee : Name}
    (ordinary : OrdinaryCallee callee) (load : ArgLoad) (rest : Option (CheckError → CheckM Unit))
    (value : ∀ k ref, CheckReads (checkExprAs prog ref b) (booked s k) (ScalarTypedAs prog (Strict s) s.vars b))
    (taken : indexFit fit = false ∨ NotConstruct prog b) :
    CheckReads (checkArg prog fit callee prm load b rest) s
      (fun _ => ScalarTypedAs prog (Strict s) s.vars b prm.ty) := by
  obtain ⟨notStr, notFun, -⟩ := opArg_forms h
  rw [checkArg_expr h notPlace]
  exact passExprReads ordinary fit _ _ _ rest notStr notFun conv noView (fun _ => typed_fixedIn taken)
    fun b ref => (value ⟨s.slotted, s.slotFrom, b, s.owed⟩ ref).sameOk (ownValue_agrees _ _ _ _ _)

/-- A place passed to a parameter that takes a value or borrows one reads
the state when its own check does, and has the parameter's type. -/
theorem placeArgument {prog : Program} {s : Check.State} {p : Place} {Q : Ty → Prop} {prm : Param}
    (conv : prm.conv = .read ∨ prm.conv = .owned) (fit : Fit) {callee : Name} (ordinary : OrdinaryCallee callee)
    (load : ArgLoad) (rest : Option (CheckError → CheckM Unit)) (plain : holdsPointer prm.ty = false)
    (known : (∀ u, prm.ty ≠ .struct u) ∨ PlainPlace prog s p)
    (fixed : ∀ t, Q t → fixedIn fit t = true)
    (value : CheckReads (checkExprAs prog (prm.conv == .read) (.place p)) s Q) :
    CheckReads (checkArg prog fit callee prm load (.place p) rest) s (fun _ => Q prm.ty) := by
  have notBound : (prm.conv == .mutable || prm.conv == .ref) = false := by rcases conv with c | c <;> rw [c] <;> rfl
  rw [Check.checkArg_placeValue _ _ _ _ _ _ _ notBound (literalOnly_ordinary ordinary prm)]
  apply CheckReads.elementOwn
  apply CheckReads.deferTail
  suffices direct : CheckReads (do
      let t ← checkExprAs prog (prm.conv == .read) (.place p)
      expectArg fit prm.ty t
      pure (← lateLocs prog (.place p), ← mark)) s (fun _ => Q prm.ty) by
    obtain ⟨c, x, t⟩ := prm
    rcases conv with c | c <;> cases c
    · simp only [Check.passPlace_read, bind_assoc]
      exact passedPlaceKnown (known.imp_left fun noStruct t s r h =>
        failsFirst (Check.expectArg_pointer h plain noStruct) s r) direct
    · simp only [Check.passPlace_owned _ _ ordinary.maker, bind_assoc]
      exact copiedKnown (known.imp_left fun noStruct t s r h =>
        failsFirst (Check.expectArg_pointer h plain noStruct) s r) direct
  apply CheckReads.bind value
  intro t typed
  apply CheckReads.bind (expectSame fit prm.ty t (fixed t typed))
  rintro _ rfl
  exact CheckReads.bind (lateLocsReads prog _ s) fun _ _ =>
    CheckReads.bind (markReads s) fun _ _ => CheckReads.pure _ typed

/-- A variable or a field is no element of a range, so a `mut` parameter
only needs that it may change. -/
theorem requireMutableArg_direct (prog : Program) {p : Place} (fit : Fit) (notIndex : ∀ q i, p ≠ .index q i)
    (notTransferred : ∀ q, p ≠ .transferred q) : requireMutableArg prog p fit = requireMutable p fit := by
  have base : rangeIndexBase prog p = pure none := by
    cases p <;> first
      | rfl
      | exact absurd rfl (notIndex _ _)
      | exact absurd rfl (notTransferred _)
  unfold requireMutableArg requireLane
  rw [base]
  rfl

/-- A value that is no view, or a part of a variable, passed `mut` is in a place that
may change. -/
theorem requirePassedMutReads {prog : Program} {s : Check.State} {p : Place} {fit : Fit} {u : Ty} {Q : Unit → Prop}
    (callee : Name) (direct : isView u = false ∨ ∀ x, p ≠ .var x) (h : CheckReads (requireMutableArg prog p fit) s Q) :
    CheckReads (requirePassedMut prog callee u p fit) s Q := by
  unfold requirePassedMut
  apply CheckReads.bind (CheckReads.ofReadOnly (Check.CallInput.readonly_lookup _) s)
  intro v _
  rcases direct with plain | part
  · simpa only [plain, Bool.false_and, Bool.false_eq_true, ite_false] using h
  · cases p with
    | var x => exact absurd rfl (part x)
    | _ => simpa only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false] using h

/-- A field of a read-only parameter cannot be passed `mut`. -/
theorem mutableFieldArgument {prog : Program} {P : List (Name × Ty)} {s : Check.State}
    {q : Place} {f : Name} {prm : Param} (root : ReadOnlyRoot P s.vars (.place (.field q f)))
    (h : fieldRead prog P (.field q f) = true) (conv : prm.conv = .mutable)
    (noView : isView prm.ty = false) (plain : holdsPointer prm.ty = false) (known : (∀ u, prm.ty ≠ .struct u) ∨ PlainPlace prog s (.field q f))
    (fit : Fit) (callee : Name) (load : ArgLoad) (rest : Option (CheckError → CheckM Unit)) :
    CheckReads (checkArg prog fit callee prm load (.place (.field q f)) rest) s (fun _ => False) := by
  obtain ⟨x, -, -, steps, -, path, -⟩ := fieldRead_parts h
  rw [Check.checkArg_placeNow _ _ _ _ _ (.field q f) _ (.inr nofun)]
  apply CheckReads.elementOwn
  apply CheckReads.bind (checkIndicesFields prog s path)
  intro _ _
  apply CheckReads.deferMatch?
  rw [Check.passPlaceArg_bound _ _ _ _ _ (by rw [conv]; rfl)]
  simp only [Check.intElemBool_field, pure_bind, Bool.false_eq_true, ite_false, conv,
    Check.passPlace_mutable _ _ _ noView plain, bind_assoc]
  apply passedKnown (known.imp_left fun noStruct t s r h =>
    failsNext (fun _ => failsFirst (Check.expectBound_pointer h plain noStruct)) s r)
  apply CheckReads.bind (Check.usePlace_true prog _ ▸ fieldTyped (Strict s) root.readable h true)
  intro t _
  refine CheckReads.bind (requirePassedMutReads (Q := fun _ => False) callee (.inr (by simp)) ?_) fun _ f => f.elim
  rw [requireMutableArg_direct prog fit (p := .field q f) (by simp) (by simp)]
  exact fieldNotMutable root h fit

/-- No scalar type is one that text is written to, nor one that values are hashed
into: none goes to a parameter that takes any writer or any hasher (`openTrait?`). -/
theorem scalarNotOpen (prog : Program) {t : Ty} (value : ValueTy t) (target : Ty) :
    (openTrait? target).any (conformsTo prog t) = false := by
  have writer : ("Writer" == "KeyElement") = false := by decide
  have hasher : ("Hasher" == "KeyElement") = false := by decide
  have each : ∀ k, k = "Writer" ∨ k = "Hasher" → conformsTo prog t k = false := by
    rintro k (rfl | rfl) <;> rcases value with rfl | rfl | rfl <;>
      simp [conformsTo, conformsTo.meets, writer, hasher, isTypeValueTy, typeValueOf?, intTraits, mathTraitNames, boolTraits]
  unfold openTrait?
  split
  · exact each _ (.inl rfl)
  · split
    · exact each _ (.inr rfl)
    · rfl

/-- A value bound to a `mut` parameter has the parameter's type. -/
theorem expectBoundSame {s : Check.State} (prog : Program) (fit : Fit) (target t : Ty) (value : ValueTy t) :
    CheckReads (expectBound prog fit target t) s (fun _ => t = target) := by
  unfold expectBound
  split
  · rename_i same
    refine CheckReads.pure _ ?_
    rw [scalarNotOpen prog value, Bool.or_false] at same
    rcases value with rfl | rfl | rfl <;> cases target <;> simp_all [sameShape]
  · split
    · exact CheckReads.fail _
    · exact expectSame fit target t (fixedIn_value value)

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
parameter reads the state and types the argument at the parameter's type.
The argument of a `mut` parameter is a variable. -/
theorem scalarArgument {prog : Program} {P : List (Name × Ty)} {s : Check.State} {b : Expr}
    {prm : Param} (fragment : OpFunctions prog) (h : opArg prog P b = true)
    (mutableField : prm.conv = .mutable → ∀ q f, b = .place (.field q f) → ReadOnlyRoot P s.vars b)
    (param : ArgParam prog prm) (known : ∀ p, b = .place p → (∀ u, prm.ty ≠ .struct u) ∨ PlainPlace prog s p)
    (fit : Fit) {callee : Name} (ordinary : OrdinaryCallee callee) (load : ArgLoad)
    (noElemMut : prm.conv = .mutable → ∀ p i, b ≠ .place (.index p i))
    (value : ∀ k ref, CheckReads (checkExprAs prog ref b) (booked s k) (ScalarTypedAs prog (Strict s) s.vars b))
    (rest : Option (CheckError → CheckM Unit)) (taken : indexFit fit = false ∨ NotConstruct prog b) :
    CheckReads (checkArg prog fit callee prm load b rest) s
      (fun _ => ScalarTypedAs prog (Strict s) s.vars b prm.ty ∧
        (prm.conv = .mutable → ∃ x, b = .place (.var x)) ∧ MutArgChangeable s.vars b prm) := by
  have here (ref : Bool) : CheckReads (checkExprAs prog ref b) s (ScalarTypedAs prog (Strict s) s.vars b) :=
    value ⟨s.slotted, s.slotFrom, s.standing, s.owed⟩ ref
  have conv := param.1
  by_cases isMut : prm.conv = .mutable
  · by_cases isPlace : ∃ p, b = .place p
    · obtain ⟨p, rfl⟩ := isPlace
      cases p with
      | var x =>
        rw [Check.checkArg_placeNow _ _ _ _ _ (.var x) _ (.inr nofun)]
        apply CheckReads.elementOwn
        apply CheckReads.bind (P := fun _ => True) (by rw [Check.checkIndices_var]; exact CheckReads.pure _ trivial)
        intro _ _
        apply CheckReads.deferMatch?
        rw [Check.passPlaceArg_bound _ _ _ _ _ (by rw [isMut]; rfl)]
        simp only [Check.intElemBool_var, pure_bind, Bool.false_eq_true, ite_false, isMut,
          Check.passPlace_mutable _ _ _ param.2.2.1 param.2.2.2, bind_assoc]
        have read := here true
        rw [scalarCheckVariableRead] at read
        apply passedKnown ((known _ rfl).imp_left fun noStruct t s r h =>
          failsNext (fun _ => failsFirst (Check.expectBound_pointer h param.2.2.2 noStruct)) s r)
        apply CheckReads.bind read
        intro t typed
        have valued := typed.valueTy fun _ _ eq => by cases eq
        apply CheckReads.bind (requirePassedMutReads callee (.inl (by rcases valued with rfl | rfl | rfl <;> rfl))
          (requireMutableArg_direct prog fit (p := .var x) (by simp) (by simp) ▸ requireMutableReads (.var x) fit s))
        intro _ change
        apply CheckReads.bind (expectBoundSame prog fit prm.ty t valued)
        rintro _ rfl
        apply CheckReads.bind (markReads s)
        intro k _
        exact CheckReads.pure _ ⟨typed, fun _ => ⟨x, rfl⟩, fun _ y eq => by cases eq; exact change⟩
      | field q f =>
        have field : fieldRead prog P (.field q f) = true := by simpa [opArg, opExpr] using h
        exact (mutableFieldArgument (mutableField isMut q f rfl) field isMut param.2.2.1 param.2.2.2 (known _ rfl) fit callee load rest).weaken
          fun _ never => never.elim
      | index q i => exact (noElemMut isMut q i rfl).elim
      | transferred q => simp [opArg, opExpr, fieldRead] at h
      | deref x e => simp [opArg, opExpr, fieldRead] at h
    · exact (notPlaceMut fragment h isMut param.2.2.1 (fun p e => isPlace ⟨p, e⟩) fit ordinary load rest value taken).weaken
        fun _ f => f.elim
  · have conv' : prm.conv = .read ∨ prm.conv = .owned := by
      rcases conv with c | c | c
      · exact .inl c
      · exact .inr c
      · exact absurd c isMut
    have typed : CheckReads (checkArg prog fit callee prm load b rest) s
        (fun _ => ScalarTypedAs prog (Strict s) s.vars b prm.ty) := by
      by_cases isPlace : ∃ p, b = .place p
      · obtain ⟨p, rfl⟩ := isPlace
        exact placeArgument conv' fit ordinary load rest param.2.2.2 (known _ rfl) (fun _ => typed_fixedIn taken) (here _)
      · exact nonPlaceArgument h (fun p e => isPlace ⟨p, e⟩) conv' param.2.2.1 fit ordinary load rest value taken
    exact typed.weaken fun _ typed => ⟨typed, fun m => absurd m isMut, fun m => absurd m isMut⟩

/-- Checking a list of arguments lifts what each argument's check gives to
the entire call. -/
theorem checkedArguments {prog : Program} {s : Check.State}
    (accept : Expr → Param → Prop) (fit : Fit) {callee : Name} (ordinary : OrdinaryCallee callee) (load : ArgLoad)
    (kept : load ≠ .assigned) (n m : Nat) :
    ∀ (params : List Param) (args : List Expr),
      (∀ a ∈ args, ∀ inner pre early post, a ≠ .withDrops inner pre early post) →
      (∀ a prm, (a, prm) ∈ args.zip params → ∀ rest,
        CheckReads (checkArg prog fit callee prm load a rest) s (fun _ => accept a prm)) →
      CheckReads (checkArgs prog fit callee load params args n m) s (fun _ =>
        args.length = params.length ∧ ∀ a prm, (a, prm) ∈ args.zip params → accept a prm)
  | [], [], _, _ => by
    rw [checkArgs_nil]
    exact CheckReads.pure _ ⟨rfl, by simp⟩
  | [], _ :: _, _, _ | _ :: _, [], _, _ => by
    first | rw [checkArgs_short] | rw [checkArgs_long]
    exact CheckReads.fail _
  | prm :: prms, a :: rest, bare, each => by
    rw [checkArgs_cons _ _ _ _ _ _ _ _ _ _ ordinary.notSetter kept,
      argChecked_other (load := load) (bare _ (.head _))]
    apply CheckReads.bind ((each a prm (by simp) _).sameOk (elementArg_agrees _ _ _))
    intro l typed
    apply CheckReads.bind (checkedArguments accept fit ordinary load kept n m prms rest
      (fun b mem => bare b (.tail _ mem)) (fun b q mem => each b q (by simp [mem])))
    rintro ls ⟨length, typedRest⟩
    refine CheckReads.pure _ ⟨by simp [length], fun b q mem => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | mem
    · exact typed
    · exact typedRest b q mem

/-- Checking the arguments of a call against scalar and struct
parameters, in order, reads the state, finds one argument for each
parameter, and types each at its parameter's type. -/
theorem scalarArguments {prog : Program} {L R : List Name} {P : List (Name × Ty)} {s : Check.State}
    (fragment : OpFunctions prog) (locals : LocalVars L R P s.vars)
    (fit : Fit) {callee : Name} (ordinary : OrdinaryCallee callee) (load : ArgLoad) (kept : load ≠ .assigned)
    (n m : Nat) (params : List Param) (args : List Expr) (paramsOk : ∀ prm ∈ params, ArgParam prog prm)
    (noStruct : ∀ prm ∈ params, ∀ u, prm.ty ≠ .struct u)
    (fields : ∀ a ∈ args, opArg prog P a = true) (noElemMut : NoMutableElement args params)
    (value : ∀ a ∈ args, ∀ k ref, CheckReads (checkExprAs prog ref a) (booked s k)
      (ScalarTypedAs prog (Strict s) s.vars a)) (taken : indexFit fit = false) :
    CheckReads (checkArgs prog fit callee load params args n m) s (fun _ =>
      args.length = params.length ∧ ∀ a prm, (a, prm) ∈ args.zip params →
        ScalarTypedAs prog (Strict s) s.vars a prm.ty ∧
        (prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧ MutArgChangeable s.vars a prm) := by
  refine checkedArguments _ fit ordinary load kept n m params args (fun a mem => (opArg_forms (fields a mem)).2.2.2.2.1)
    fun a prm mem rest => ?_
  have ha := (List.of_mem_zip mem).1
  exact scalarArgument fragment (fields _ ha) (fun _ _ _ _ => locals.readOnlyRoot)
    (paramsOk _ (List.of_mem_zip mem).2) (fun _ _ => .inl (noStruct _ (List.of_mem_zip mem).2)) fit ordinary load (noElemMut _ _ mem) (value _ ha) rest
    (.inl taken)

end ScalarCheck

end MojoGrimoire.Soundness
