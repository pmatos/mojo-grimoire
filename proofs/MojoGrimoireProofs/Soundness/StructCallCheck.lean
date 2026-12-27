import MojoGrimoireProofs.Soundness.StructArgument
import MojoGrimoireProofs.Soundness.ScalarExclusive
import MojoGrimoireProofs.Check.BareLocations
import MojoGrimoireProofs.Soundness.CallFinish

/-!
The check of a call of the fragment once its callee's signature is found:
a function of the program or an initializer. Besides mutable scalar variables, a
function can borrow read-only struct parameters and their fields.
These borrows may repeat. The check rechecks
places, requires that each variable passed `mut` may change and that no
two reach the same variable, records the variables they reach as changed,
and returns the signature's result, changing nothing else.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A derivation types a value, or a construction of a struct. -/
theorem ScalarTypedAs.valueOrStruct {prog : Program} {strict : Prop} {vars : List VarState} {e : Expr} {t : Ty}
    (h : ScalarTypedAs prog strict vars e t) : ValueTy t ∨ ∃ S, t = .struct S := by
  cases e with
  | call f args =>
    cases h with
    | construct | initializer => exact .inr ⟨_, rfl⟩
    | call _ _ result => exact .inl result
    | len => exact .inl (.inl rfl)
    | lenList => exact .inl (.inl rfl)
    | print => exact .inl (.inr (.inr rfl))
  | _ => exact .inl (h.valueTy fun _ _ eq => by cases eq)

/-- An expression of the fragment is no construction. -/
theorem opExpr_notConstruct {prog : Program} {P : List (Name × Ty)} {e : Expr}
    (h : opExpr prog P e = true) : NotConstruct prog e := by
  intro S args eq
  subst eq
  simp only [opExpr, Bool.and_eq_true] at h
  exact constructs_free (Bool.and_eq_true_iff.mp h.1.2).1

/-- A call of the fragment's expressions calls a function that runs no
code of a struct. -/
theorem opExpr_free {prog : Program} {P : List (Name × Ty)} {f : Name} {args : List Expr}
    (h : opExpr prog P (.call f args) = true) : structFree prog f = true := by
  simp only [opExpr, opFree, Bool.and_eq_true] at h
  exact h.1.2.1

/-- A variable that the struct parameters do not name is a scalar or a
list. -/
theorem LocalVars.unnamed {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (locals : LocalVars L R P vars) {f : Name} (notP : P.lookup f = none) :
    ∀ v ∈ vars, v.name = f → (v.ty = .int ∨ v.ty = .bool) ∨ ∃ u, v.ty = .list u := by
  intro v mem name
  rcases locals v mem with ⟨-, -, ⟨-, ⟨-, ty⟩ | ⟨-, u, ty, -⟩⟩ | ⟨named, -⟩⟩ | ⟨-, -, -, ty, -⟩
  · exact .inl ty
  · exact .inr ⟨u, ty⟩
  · rw [name, notP] at named
    cases named
  · exact .inl ty

/-- Each extra argument form is a place, and the corresponding
parameter borrows a struct. -/
theorem opActuals_parts {prog P} : ∀ {args params}, opActuals prog P args params = true →
    (∀ a ∈ args, opArg prog P a = true ∨ ∃ p, a = .place p) ∧
    ∀ a prm, (a, prm) ∈ args.zip params →
      opArg prog P a = true ∨ structParam prog prm = true ∧ forwardPlace prog P a = true
  | [], _, _ => by simp
  | a :: rest, params, h => by
    obtain ⟨head, tail⟩ := opActuals_cons h
    obtain ⟨all, paired⟩ := opActuals_parts tail
    constructor
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | mem
      · refine head.imp_right fun hb => ?_
        obtain ⟨p, _, _, _, eq, -⟩ := forwardPlace_parts hb
        exact ⟨p, eq⟩
      · exact all b mem
    · cases params with
      | nil => simp
      | cons prm prms =>
        intro b q mem
        simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
        rcases mem with ⟨rfl, rfl⟩ | mem
        · simp only [opActuals, Bool.and_eq_true, Bool.or_eq_true, List.head?_cons, Option.any_some] at h
          exact h.1
        · exact paired b q mem

/-- An argument that is a place holds no pointer where no variable does. -/
theorem plainArgument {prog : Program} {s : Check.State} {P : List (Name × Ty)} {p : Place}
    (h : opArg prog P (.place p) = true) (plain : ∀ v ∈ s.vars, holdsPointer v.ty = false)
    (roots : ∀ x t v, P.lookup x = some t → s.vars.find? (·.name == x) = some v → v.ty = t)
    (indexed : ∀ q i, p = .index q i → ScalarCheck.PlainPlace prog s p) : ScalarCheck.PlainPlace prog s p := by
  cases p with
  | var x =>
    refine ⟨by rw [Check.checkIndices_var]; exact CheckReads.pure _ trivial, ?_⟩
    rw [Check.placeTy_var]
    exact CheckReads.bind (lookupFound x s) fun v found =>
      CheckReads.pure _ (plain v (List.mem_of_find?_eq_some found))
  | field q f =>
    obtain ⟨x, t, u, steps, inP, path, typed, scalar, -⟩ :=
      fieldRead_parts (show fieldRead prog P (.field q f) = true by simpa [opArg, opExpr] using h)
    exact plainFields path fun v found => ⟨u, by rw [roots x t v inP found]; exact typed, by
      rcases scalar with rfl | rfl <;> rfl⟩
  | index q i => exact indexed q i rfl
  | transferred q => simp [opArg, opExpr, fieldRead] at h
  | deref x e => simp [opArg, opExpr, fieldRead] at h

/-- Whether the values in brackets of a callee fit it is read from the state. -/
theorem checkOptionsReads (prog : Program) (f : Name) (args : List Expr) (s : Check.State) :
    CheckReads (checkOptions prog f args) s (fun _ => True) :=
  CheckReads.ofReadOnly (checkOptions_readonly prog f args) s

/-- Neither a construction nor the call of a function takes a vector for an index. -/
theorem callFit_noIndex (construct : Bool) (t : Ty) : indexFit (if construct then .init t else .call) = false := by
  cases construct <;> rfl

/-- Checking a forwarded place reads its fields from the caller's
parameter and compares the resulting struct type with the callee's. -/
theorem checkForwarded {prog : Program} {s : Check.State} {P : List (Name × Ty)}
    {a : Expr} {prm : Param} (plain : ∀ v ∈ s.vars, holdsPointer v.ty = false)
    (readOnly : ReadOnlyRoot P s.vars a) (param : structParam prog prm = true)
    (borrowed : forwardPlace prog P a = true) (fit : Fit) {f : Name} (ordinary : OrdinaryCallee f) (load : ArgLoad)
    (rest : Option (CheckError → CheckM Unit)) (taken : indexFit fit = false) :
    CheckReads (checkArg prog fit f prm load a rest) s (fun _ => Forwarded prog s.vars a prm) := by
  obtain ⟨p, x, t, S, rfl, root, named, typed⟩ := forwardPlace_parts borrowed
  obtain ⟨steps, path⟩ := fieldSteps_of_root root typed
  have conv := (passedByValue_struct param).2
  have value : CheckReads (checkExprAs prog (prm.conv == .read) (.place p)) s
      (fun u => (u = .struct S ∧ holdsPointer u = false) ∧ (prm.ty = .struct S → Forwarded prog s.vars (.place p) prm)) := by
    rw [conv, show (Conv.read == Conv.read) = true from rfl, Check.checkExprAs_placeRef]
    apply CheckReads.bind (checkIndicesFields prog s path)
    intro _ _
    cases found : s.vars.find? (·.name == x) with
    | none =>
      have never : CheckReads (readPlace prog p) s (fun _ => False) := by
        rw [Check.readPlace_eq]
        exact CheckReads.bind (placeTyFound prog s path) fun _ ⟨v, hv⟩ => by rw [found] at hv; cases hv
      exact never.weaken fun _ f => f.elim
    | some v =>
      obtain ⟨type, read, structTy⟩ := readOnly p x t v rfl root named found
      rw [← type] at typed
      refine (readPlaceFields found (by intros; simp [read]) (by intros; simp [read]) path typed).weaken ?_
      rintro _ rfl
      exact ⟨⟨rfl, pathTy_plain typed (plain v (List.mem_of_find?_eq_some found))⟩, fun ty => ⟨param, p, x, v, rfl, root, found, read, structTy, by rw [ty]; exact typed⟩⟩
  refine (ScalarCheck.placeArgument (.inl conv) fit ordinary load rest (plainParam (.inr param))
    (.inr (plainFields path fun v found => ?_)) ?_ value).weaken fun _ h => h.2 h.1.1
  · obtain ⟨type, -⟩ := readOnly p x t v rfl root named found
    rw [← type] at typed
    exact ⟨_, typed, pathTy_plain typed (plain v (List.mem_of_find?_eq_some found))⟩
  rintro _ ⟨⟨rfl, none⟩, -⟩
  exact ScalarCheck.fixedIn_call taken (by simp only [ScalarCheck.fixedTy, none, Bool.not_false])

/-- Arguments typed at the fields of a fieldwise initializer are typed at
the struct's fields. -/
theorem typed_fields {prog : Program} {strict : Prop} {vars : List VarState} {args : List Expr}
    {fields : List (Name × Ty)}
    (typed : ∀ a prm, (a, prm) ∈ args.zip (fields.map fun (x, t) => (⟨.owned, x, t⟩ : Param)) →
      ¬ Forwarded prog vars a prm → ScalarTypedAs prog strict vars a prm.ty) :
    ∀ a d, (a, d) ∈ args.zip fields → ScalarTypedAs prog strict vars a d.2 := by
  intro a d mem
  apply typed a ⟨.owned, d.1, d.2⟩
  · rw [List.zip_map_right]
    exact List.mem_map.mpr ⟨(a, d), mem, rfl⟩
  · intro borrow
    simpa [structParam] using borrow.1

/-- Checking a call of the fragment whose signature `sig` has parameters
that its arguments are passed to and no origin, and that passes no list
element to a `mut` parameter, once the signature is found, reads the
state, whatever misfit the call computes from it. Success finds one argument for each parameter, typed at its
parameter's type, a variable that may change for each `mut` parameter,
no two of which reach the same variable, and gives the signature's
result. -/
theorem sigCallReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {f : Name}
    {args : List Expr} (mode : ScalarMode s) (fragment : OpFunctions prog) (ordinary : OrdinaryCallee f)
    (sig : Signature)
    (locals : CallVars prog P s.vars args sig.params) (origin : sig.origin = none) (params : ∀ prm ∈ sig.params, ArgParam prog prm)
    (fields : opActuals prog P args sig.params = true) (fit : Fit) (taken : indexFit fit = false) (typing : CheckM Unit) (misfit : Option CheckError)
    (asRef late : Bool) (noElemMut : NoMutableElement args sig.params)
    (argChecks : ∀ a ∈ args, opArg prog P a = true → ∀ k ref,
      CheckReads (checkExprAs prog ref a) (booked s k) (ScalarTypedAs prog (Strict s) s.vars a))
    (indexed : ∀ a ∈ args, opArg prog P a = true → ∀ q i, a = .place (.index q i) → ∀ k,
      ScalarCheck.PlainPlace prog (booked s k) (.index q i)) :
    CheckReads (do
      let locs ← locationArgs prog sig.params args
      Check.callOrder typing misfit (callLocations f sig.params locs)
        (checkArgs prog fit f .call sig.params args sig.params.length args.length)
        (finishCall prog asRef late f sig args)) s
      (fun t => t = sig.result ∧ args.length = sig.params.length ∧
        (∀ a prm, (a, prm) ∈ args.zip sig.params →
          ¬ Forwarded prog s.vars a prm → ScalarTypedAs prog (Strict s) s.vars a prm.ty) ∧
        (∀ a prm, (a, prm) ∈ args.zip sig.params → prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧
        ((mutNames args sig.params).map (varRoot s.vars)).Nodup ∧ MutChangeable s.vars args sig.params) := by
  obtain ⟨fieldsAll, paired⟩ := opActuals_parts fields
  have noDrops : ∀ a ∈ args, ∀ inner pre early post, a ≠ .withDrops inner pre early post := by
    rintro a mem inner pre early post rfl
    simpa [opArg, opExpr] using fieldsAll _ mem
  apply CheckReads.bind (ScalarCheck.scalarLocationArgs fragment sig.params args params fieldsAll)
  intro locs hlocs
  rw [Check.callOrder_eq, checkExclusive_call ordinary.noMethod fun p mem => (params p mem).2.2.2]
  let s1 : Check.State := {s with slotted := true, slotFrom := s.deferred.size, owed := false}
  refine CheckReads.operation (P := fun _ => args.length = sig.params.length ∧
      (∀ a prm, (a, prm) ∈ args.zip sig.params → (¬ Forwarded prog s.vars a prm → ScalarTypedAs prog (Strict s) s.vars a prm.ty) ∧
        (prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧ MutArgChangeable s.vars a prm) ∧
      ((mutNames args sig.params).map (varRoot s.vars)).Nodup) ?_ ?_
  · apply CheckReads.bind (CheckReads.rejectMisfit _ _ _)
    intro _ _
    apply CheckReads.bind (ScalarCheck.checkedArguments (s := s1)
      (fun a prm => (¬ Forwarded prog s.vars a prm → ScalarTypedAs prog (Strict s) s.vars a prm.ty) ∧
        (prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧ MutArgChangeable s.vars a prm)
      fit ordinary .call (by simp) sig.params.length args.length sig.params args noDrops ?_)
    · rintro ks ⟨arity, each⟩
      apply CheckReads.bind (ScalarCheck.exclusiveMut s1 s.vars _
        (hlocs (fun a prm mem => (each a prm mem).2.1) locals.shape locals.varOrigins))
      intro _ exclusive
      exact CheckReads.pure _ ⟨arity, each, exclusive⟩
    · intro a prm mem rest
      obtain ⟨ha, hp⟩ := List.of_mem_zip mem
      by_cases field : opArg prog P a = true
      · have mutableField : prm.conv = .mutable → ∀ q f, a = .place (.field q f) → ReadOnlyRoot P s.vars a :=
          fun mutableParam q f eq => (locals.fields a prm mem).resolve_right (fun h => h.2 mutableParam q f eq)
        exact (ScalarCheck.scalarArgument (s := s1) fragment field mutableField (params _ hp)
          (fun p eq => .inr (by
            subst eq
            exact plainArgument (s := s1) field locals.varOrigins.plain locals.roots fun q i eq => by
              subst eq
              exact indexed _ ha field q i rfl ⟨true, s.deferred.size, s.standing, false⟩)) fit ordinary .call
          (noElemMut _ _ mem) (fun k ref => argChecks a ha field k ref) rest (.inl taken)).weaken
            fun _ ⟨typed, rest⟩ => ⟨fun _ => typed, rest⟩
      · obtain ⟨param, borrow⟩ := (paired a prm mem).resolve_left field
        have read := (passedByValue_struct param).2
        have immutable : prm.conv ≠ .mutable := by simp [read]
        have root := (locals.fields a prm mem).resolve_right (fun h => field h.1)
        exact (checkForwarded (s := s1) locals.varOrigins.plain root param borrow fit ordinary .call rest taken).weaken fun _ forward =>
          ⟨fun no => absurd forward no, fun m => absurd m immutable, fun m => absurd m immutable⟩
  · rintro ks ⟨arity, each, exclusive⟩
    refine (ScalarCheck.finishReads (s := {s with slotFrom := s.deferred.size, owed := false}) ⟨mode.phase, mode.quiet⟩ fragment
      ordinary sig locals.shape locals.varOrigins origin params fields (Nat.le_refl _) asRef late
      (fun a prm mem => (each a prm mem).2.1) ks).weaken ?_
    rintro _ rfl
    exact ⟨rfl, arity, fun a prm mem => (each a prm mem).1, fun a prm mem => (each a prm mem).2.1, exclusive,
      MutChangeable.of_args fun a prm mem => (each a prm mem).2.2⟩

end MojoGrimoire.Soundness
