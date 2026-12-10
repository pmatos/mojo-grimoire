import MojoGrimoire.Soundness.StructArgument

/-!
The check of a call of the fragment once its callee's signature is found:
a function of the program, or the fieldwise initializer of a struct that
a construction calls. The only locations passed are the variables passed
`mut`, once each argument has its parameter's type: a place has the type
`Int` or `Bool`, so none goes to a struct parameter. The check rechecks
places, requires that each variable passed `mut` may change, records the
variables passed `mut` as changed, and returns the
signature's result, changing nothing else.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A place is typed `Int` or `Bool`. -/
theorem ScalarTypedAs.place_scalar {prog : Program} {strict : Prop} {vars : List VarState} {p : Place} {t : Ty}
    (h : ScalarTypedAs prog strict vars (.place p) t) : t = .int ∨ t = .bool := by
  cases h with
  | var _ _ scalar _ | refVar _ _ scalar _ | elem _ _ _ scalar _ _ => exact scalar
  | field _ _ _ _ _ scalar => exact scalar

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

/-- No variable passed `mut` is a reference among `R` when no argument of
a `mut` parameter names one. -/
theorem NoMutableRef.notRef {R : List Name} : ∀ {args : List Expr} {params : List Param},
    NoMutableRef R args params → ∀ x ∈ mutNames args params, x ∉ R
  | a :: args, prm :: prms, h, x, mem => by
    simp only [mutNames, List.mem_append] at mem
    rcases mem with here | there
    · by_cases conv : prm.conv = .mutable
      · simp only [conv, beq_self_eq_true, ite_true] at here
        split at here
        · rw [List.mem_singleton] at here
          subst here
          simpa [namesRef] using h (.place (.var x)) prm (by simp) conv
        · simp at here
      · simp [conv] at here
    · exact NoMutableRef.notRef (fun b q m => h b q (by simp [m])) x there
  | [], _, _, x, mem | _ :: _, [], _, x, mem => by simp [mutNames] at mem

/-- In a frame of the fragment, a variable passed `mut` that is no
reference among `R` is no reference bound with `ref`. -/
theorem NoMutableRef.plain {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    {args : List Expr} {params : List Param} (locals : LocalVars L R P vars)
    (noRefMut : NoMutableRef R args params) : ∀ x ∈ mutNames args params, ScalarCheck.PlainVar vars x :=
  fun x mem _ found => locals.access (List.mem_of_find?_eq_some found)
    ((eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)) ▸ NoMutableRef.notRef noRefMut x mem)

/-- Arguments typed at their parameters' types, with a variable for each
`mut` parameter, are where their parameters take them. -/
theorem ScalarCheck.PassedShapes.of_typed {prog : Program} {strict : Prop} {vars : List VarState}
    {args : List Expr} {params : List Param}
    (typed : ∀ a prm, (a, prm) ∈ args.zip params → ScalarTypedAs prog strict vars a prm.ty)
    (places : ∀ a prm, (a, prm) ∈ args.zip params → prm.conv = .mutable → ∃ x, a = .place (.var x)) :
    ScalarCheck.PassedShapes prog args params := by
  intro a prm mem
  refine ⟨places a prm mem, fun param p ha => ?_⟩
  subst ha
  obtain ⟨S, hS⟩ := structParam_ty param
  rcases (typed _ prm mem).place_scalar with h | h <;> rw [hS] at h <;> cases h

/-- Checking again the literals among arguments of the fragment reads the
state: there are none. -/
theorem scalarRecheckLiterals {P : List (Name × Ty)} (prog : Program) (s : Check.State) :
    ∀ (args : List Expr) (ks : List Nat), (∀ a ∈ args, opArg prog P a = true) →
      CheckReads (recheckLiterals prog args ks) s (fun _ => True)
  | a :: rest, k :: ks, fields => by
    rw [Check.recheckLiterals_cons prog a rest k ks (ScalarCheck.scalarLiteralLocs (fields a (.head _)))]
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
      ScalarTypedAs prog strict vars a prm.ty) :
    ∀ a d, (a, d) ∈ args.zip fields → ScalarTypedAs prog strict vars a d.2 := by
  intro a d mem
  apply typed a ⟨.owned, d.1, d.2⟩
  rw [List.zip_map_right]
  exact List.mem_map.mpr ⟨(a, d), mem, rfl⟩

/-- Checking a call of the fragment whose signature `sig` has parameters
that its arguments are passed to and no origin, and that passes no list
element to a `mut` parameter, once the signature is found, reads the
state. Success finds one argument for each parameter, typed at its
parameter's type, a distinct variable for each `mut` parameter, and gives
the signature's result. No variable passed `mut` is a reference, when no
argument of a `mut` parameter names one. -/
theorem sigCallReads {prog : Program} {L R : List Name} {P : List (Name × Ty)} {s : Check.State} {f : Name}
    {args : List Expr} (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : LocalVars L R P s.vars)
    (callee : structFree prog f = true ∨ constructs prog f = true) (sig : Signature)
    (origin : sig.origin = none) (params : ∀ prm ∈ sig.params, ArgParam prog prm)
    (fields : opArgs prog P args = true) (fit : Fit) (asRef late : Bool)
    (noElemMut : NoMutableElement args sig.params) (noRefMut : NoMutableRef R args sig.params)
    (argChecks : ∀ a ∈ args, ∀ ref,
      CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a)) :
    CheckReads (do
      let locs ← locationArgs prog sig.params args
      let ks ← callOrder (ownArgs prog args) (arityMisfit fit f sig.params.length args.length) locs
        (checkArgs prog fit f .call sig.params args sig.params.length args.length)
      finishCall prog asRef late f sig args ks) s
      (fun t => t = sig.result ∧ args.length = sig.params.length ∧
        (∀ a prm, (a, prm) ∈ args.zip sig.params → ScalarTypedAs prog (Strict s) s.vars a prm.ty) ∧
        (∀ a prm, (a, prm) ∈ args.zip sig.params → prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧
        (mutNames args sig.params).Nodup ∧ MutChangeable s.vars args sig.params ∧
        ∀ x ∈ mutNames args sig.params, ScalarCheck.PlainVar s.vars x) := by
  have fieldsAll : ∀ a ∈ args, opArg prog P a = true := by
    rw [opArgs_eq_all, List.all_eq_true] at fields
    exact fields
  have noDrops : ∀ a ∈ args, ∀ inner pre early post, a ≠ .withDrops inner pre early post := by
    intro a mem inner pre early post h
    subst h
    simpa [opArg, opExpr] using fieldsAll (.withDrops inner pre early post) mem
  have whole := locals.varOrigins
  apply CheckReads.bind (ScalarCheck.scalarLocationArgs fragment sig.params args params fieldsAll)
  intro locs hlocs
  rw [Check.callOrder_eq]
  simp only [bind_assoc]
  have inner : CheckReads (do
      if let some err := arityMisfit fit f sig.params.length args.length then throw err
      Check.copyLast (checkArgs prog fit f .call sig.params args sig.params.length args.length)) s
      (fun ks => args.length = sig.params.length ∧
        (∀ a prm, (a, prm) ∈ args.zip sig.params → ScalarTypedAs prog (Strict s) s.vars a prm.ty) ∧
        ks.map Prod.fst = args.map ScalarCheck.scalarPlaces ∧
        (∀ a prm, (a, prm) ∈ args.zip sig.params → prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧
        ∀ a prm, (a, prm) ∈ args.zip sig.params → MutArgChangeable s.vars a prm) := by
    split
    · exact CheckReads.fail _
    · exact CheckReads.copyLast (ScalarCheck.scalarArguments fragment locals fit f .call _ _ sig.params
        args params fieldsAll noElemMut argChecks)
  apply CheckReads.bind (CheckReads.typedFirst _ inner)
  rintro ks ⟨arity, typed, -, places, change⟩
  have shapes := ScalarCheck.PassedShapes.of_typed typed places
  have plain := NoMutableRef.plain locals noRefMut
  rw [hlocs shapes plain]
  apply CheckReads.bind (ScalarCheck.exclusiveMut s _)
  intro _ exclusive
  simp only [pure_bind, Check.finishCall_eq, Check.recheckArgs_eq, bind_assoc, lateGetter_field callee,
    Bool.and_false, Check.finishGetterLoads_clean prog _ _ (ScalarCheck.scalarGettersCleanup prog fields),
    Bool.false_eq_true, ite_false, pure_bind]
  have noTransfer : ∀ a ∈ args, ∀ p, a ≠ .transfer p := fun a mem p => opArg_not_transfer (fieldsAll a mem) p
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
  rw [hqs shapes]
  apply CheckReads.bind (CheckReads.forIn_unit _ _ fun q mem => ?_)
  rotate_left
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact CheckReads.bind (ScalarCheck.changePlaceReads prog s x whole (plain x hx)) fun _ _ =>
      CheckReads.pure _ trivial
  intro _ _
  rw [Check.refResult_none prog asRef args origin]
  have notInst : s.phase ≠ .inst := by rcases mode.phase with h | h <;> rw [h] <;> intro e <;> cases e
  apply CheckReads.bind (ScalarCheck.recheckIntElemArgsReads prog s sig.params args ks)
  intro _ _
  apply CheckReads.bind (CheckReads.ofRun (post := fun _ => True) (fun c => Check.instCall_run prog f notInst) trivial)
  intro _ _
  exact CheckReads.pure _ ⟨rfl, arity, typed, places, exclusive, MutChangeable.of_args change, plain⟩

end MojoGrimoire.Soundness
