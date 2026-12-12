import MojoGrimoire.Soundness.StructArgument
import MojoGrimoire.Soundness.ScalarExclusive

/-!
The check of a call of the fragment once its callee's signature is found:
a function of the program, or the fieldwise initializer of a struct that
a construction calls. Besides mutable scalar variables, a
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
    | construct => exact .inr ⟨_, rfl⟩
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
  exact constructs_free h.1.2

/-- A call of the fragment's expressions calls a function that runs no
code of a struct. -/
theorem opExpr_free {prog : Program} {P : List (Name × Ty)} {f : Name} {args : List Expr}
    (h : opExpr prog P (.call f args) = true) : structFree prog f = true := by
  simp only [opExpr, Bool.and_eq_true] at h
  exact h.1.2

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

/-- Checking a forwarded place reads its fields from the caller's
parameter and compares the resulting struct type with the callee's. -/
theorem checkForwarded {prog : Program} {s : Check.State} {L R : List Name} {P : List (Name × Ty)}
    {a : Expr} {prm : Param} (locals : LocalVars L R P s.vars) (param : structParam prog prm = true)
    (borrowed : forwardPlace prog P a = true) (fit : Fit) (f : Name) :
    CheckReads (checkArg prog fit f prm .call a) s
      (fun l => Forwarded prog s.vars a prm ∧ l.1 = ScalarCheck.scalarPlaces a) := by
  obtain ⟨p, x, t, S, rfl, root, named, typed⟩ := forwardPlace_parts borrowed
  obtain ⟨steps, path⟩ := fieldSteps_of_root root
  have conv := (passedByValue_struct param).2
  obtain ⟨c, y, ty⟩ := prm
  change c = .read at conv
  subst c
  rw [Check.checkArg_readPlace, Check.checkExprAs_place]
  simp only [bind_assoc]
  apply CheckReads.bind (checkIndicesFields prog s path)
  intro _ _
  rw [Check.usePlace_true]
  cases found : s.vars.find? (·.name == x) with
  | none =>
    have never : CheckReads (readPlace prog p) s (fun _ => False) := by
      rw [Check.readPlace_eq]
      exact CheckReads.bind (placeTyFound prog s path) fun _ ⟨v, hv⟩ => by rw [found] at hv; cases hv
    exact CheckReads.bind never fun _ f => f.elim
  | some v =>
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨type, read, structTy⟩ := locals.struct (List.mem_of_find?_eq_some found) (by rwa [name])
    rw [← type] at typed
    have plain : ∀ os m o i, v.access ≠ .alias os m o i := by intros; simp [read]
    apply CheckReads.bind (readPlaceFields found plain path (typeOfPath_of_pathTy typed))
    rintro _ rfl
    apply CheckReads.bind (ScalarCheck.expectSame fit ty _)
    rintro _ rfl
    exact CheckReads.bind (ScalarCheck.markReads s) fun _ _ =>
      CheckReads.pure _ ⟨⟨param, p, x, v, rfl, root, found, read, structTy, typed⟩, rfl⟩

/-- Checking again the literals among arguments of the fragment reads the
state: there are none. -/
theorem scalarRecheckLiterals {P : List (Name × Ty)} (prog : Program) (s : Check.State) :
    ∀ (args : List Expr) (ks : List Nat), (∀ a ∈ args, opArg prog P a = true ∨ ∃ p, a = .place p) →
      CheckReads (recheckLiterals prog args ks) s (fun _ => True)
  | a :: rest, k :: ks, fields => by
    have none : literalLocs prog a = pure [] := by
      rcases fields a (.head _) with field | ⟨p, rfl⟩
      · exact ScalarCheck.scalarLiteralLocs field
      · rfl
    rw [Check.recheckLiterals_cons prog a rest k ks none]
    exact scalarRecheckLiterals prog s rest ks fun b mem => fields b (.tail _ mem)
  | [], _, _ => by rw [Check.recheckLiterals_nil]; exact CheckReads.pure _ trivial
  | _ :: _, [], _ => by rw [Check.recheckLiterals_cons_nil]; exact CheckReads.pure _ trivial

/-- The signature a construction of the fragment calls: the fieldwise
initializer of its struct, which takes each field `var`. -/
theorem constructSig {prog : Program} {f : Name} (cons : constructs prog f = true) :
    ∃ sd, findStruct prog f = some sd ∧
      callSig prog f = .ok ⟨none, sd.fields.map fun (x, t) => ⟨.owned, x, t⟩, .struct f, none, false⟩ := by
  simp only [constructs, Bool.and_eq_true, Option.any_eq_true] at cons
  obtain ⟨-, sd, found, parts⟩ := cons
  simp only [Option.isNone_iff_eq_none] at parts
  exact ⟨sd, found, Check.callSig_fieldwise found parts.1.1.2 parts.1.1.1⟩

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
    {args : List Expr} (mode : ScalarMode s) (fragment : OpFunctions prog)
    (callee : structFree prog f = true ∨ constructs prog f = true) (sig : Signature)
    (locals : CallVars prog P s.vars args sig.params) (origin : sig.origin = none) (params : ∀ prm ∈ sig.params, ArgParam prog prm)
    (fields : opActuals prog P args sig.params = true) (fit : Fit) (misfit : Check.State → Option CheckError) (asRef late : Bool)
    (noElemMut : NoMutableElement args sig.params)
    (argChecks : ∀ a ∈ args, opArg prog P a = true → ∀ ref,
      CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a)) :
    CheckReads (do
      let locs ← locationArgs prog sig.params args
      let ks ← callOrder (ownArgs prog args) (misfit (← get)) locs
        (checkArgs prog fit f .call sig.params args sig.params.length args.length)
      finishCall prog asRef late f sig args ks) s
      (fun t => t = sig.result ∧ args.length = sig.params.length ∧
        (∀ a prm, (a, prm) ∈ args.zip sig.params →
          ¬ Forwarded prog s.vars a prm → ScalarTypedAs prog (Strict s) s.vars a prm.ty) ∧
        (∀ a prm, (a, prm) ∈ args.zip sig.params → prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧
        ((mutNames args sig.params).map (varRoot s.vars)).Nodup ∧ MutChangeable s.vars args sig.params) := by
  obtain ⟨fieldsAll, paired⟩ := opActuals_parts fields
  have noDrops : ∀ a ∈ args, ∀ inner pre early post, a ≠ .withDrops inner pre early post := by
    rintro a mem inner pre early post rfl
    simpa [opArg, opExpr] using fieldsAll _ mem
  have checked := ScalarCheck.checkedArguments (prog := prog) (s := s)
    (fun a prm => ¬ Forwarded prog s.vars a prm → ScalarTypedAs prog (Strict s) s.vars a prm.ty)
    fit f .call sig.params.length args.length sig.params args noDrops
  have whole := locals.varOrigins
  apply CheckReads.bind (ScalarCheck.scalarLocationArgs fragment sig.params args params fieldsAll)
  intro locs hlocs
  apply CheckReads.bindGet
  intro _
  rw [Check.callOrder_eq]
  simp only [bind_assoc]
  apply CheckReads.bind (CheckReads.rejectMisfit _ _ s)
  intro _ _
  refine CheckReads.bind (checked ?_) ?_
  · intro a prm mem
    obtain ⟨ha, hp⟩ := List.of_mem_zip mem
    by_cases field : opArg prog P a = true
    · have mutableField : prm.conv = .mutable → ∀ q f, a = .place (.field q f) → ∃ L R, LocalVars L R P s.vars := by
        intro mutableParam q f eq
        exact locals.fields.resolve_right (fun only => (only a prm mem).2 mutableParam q f eq)
      exact (ScalarCheck.scalarArgument fragment field mutableField (params _ hp) fit f .call
        (noElemMut _ _ mem) (argChecks a ha field)).weaken fun _ ⟨typed, rest⟩ => ⟨fun _ => typed, rest⟩
    · obtain ⟨param, borrow⟩ := (paired a prm mem).resolve_left field
      have read := (passedByValue_struct param).2
      have immutable : prm.conv ≠ .mutable := by simp [read]
      obtain ⟨L, R, context⟩ := locals.fields.resolve_right (fun only => field (only a prm mem).1)
      exact (checkForwarded context param borrow fit f).weaken fun _ ⟨forward, locs⟩ =>
        ⟨fun no => absurd forward no, locs, fun m => absurd m immutable, fun m => absurd m immutable⟩
  rintro ks ⟨arity, typed, -, places, change⟩
  apply CheckReads.bind (ScalarCheck.exclusiveMut s s.vars _ (hlocs places locals.shape))
  intro _ exclusive
  simp only [pure_bind, Check.finishCall_eq, Check.recheckArgs_eq, bind_assoc, lateGetter_field callee,
    Bool.and_false, Check.finishGetterLoads_clean prog _ _ (ScalarCheck.scalarGettersCleanup prog fields),
    Bool.false_eq_true, ite_false, pure_bind]
  have noTransfer : ∀ a ∈ args, ∀ p, a ≠ .transfer p := by
    intro a mem p
    rcases fieldsAll a mem with field | ⟨q, rfl⟩
    · exact opArg_not_transfer field p
    · simp
  rw [Check.consumedArgs_of_noTransfer sig.params args noTransfer]
  simp only [List.forIn_nil, pure_bind]
  apply CheckReads.bind (ScalarCheck.recheckLocsReads prog s ks)
  intro _ _
  apply CheckReads.bind (scalarRecheckLiterals prog s _ _ fieldsAll)
  intro _ _
  rw [Check.forM_checkArgLiteralDrops_other prog args noDrops]
  simp only [pure_bind]
  apply CheckReads.bind (ScalarCheck.scalarChangedArgs (s := s) fragment sig.params args params fieldsAll)
  intro qs hqs
  rw [hqs places]
  apply CheckReads.bind (CheckReads.forIn_unit _ _ fun q mem => ?_)
  rotate_left
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact CheckReads.bind (ScalarCheck.changeVarReads prog s x (locals.shape) whole) fun _ _ =>
      CheckReads.pure _ trivial
  intro _ _
  rw [Check.refResult_none prog asRef args origin]
  have notInst : s.phase ≠ .inst := by rcases mode.phase with h | h <;> rw [h] <;> intro e <;> cases e
  apply CheckReads.bind (ScalarCheck.recheckIntElemArgsReads prog s sig.params args ks)
  intro _ _
  apply CheckReads.bind (CheckReads.ofRun (post := fun _ => True) (fun c => Check.instCall_run prog f notInst) trivial)
  intro _ _
  exact CheckReads.pure _ ⟨rfl, arity, typed, places, exclusive, MutChangeable.of_args change⟩

end MojoGrimoire.Soundness
