import MojoGrimoire.Check.Cycles

/-!
What the checker's tables of a program say, one case at a time: whether a
parameter takes its argument by value, the signature a call finds, which
callees read a getter late, which structs and fields a name finds, and
which structs have a destructor. Proofs reach these functions through the lemmas here, and only
these lemmas unfold them (ADR-2026-12-04-1042). A type that a variable may have names no struct that the program does
not declare, and two programs that declare the same struct names give a
type the same unknown names and the same errors of its names (#237).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

theorem passedByValue_owned (prog : Program) {prm : Param} (h : prm.conv = .owned) :
    passedByValue prog prm = true := by
  simp [passedByValue, h]

theorem passedByValue_mutable (prog : Program) {prm : Param} (h : prm.conv = .mutable) :
    passedByValue prog prm = false := by
  simp [passedByValue, h]

theorem passedByValue_read (prog : Program) {prm : Param} (h : prm.conv = .read) :
    passedByValue prog prm = byValueIn prog prm.ty := by
  simp [passedByValue, h]

/-- An `Int`, a `Bool` and `None` are passed by value. -/
theorem byValueIn_scalar (prog : Program) {t : Ty} (h : t = .int ∨ t = .bool ∨ t = .noneType) :
    byValueIn prog t = true := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- A struct of the program has its own declaration as its data. Only a name
that the program does not declare is looked up among the types of `range`. -/
theorem dataStruct_found {prog : Program} {s : Name} {sd : StructDecl} (found : findStruct prog s = some sd) :
    dataStruct prog s = some sd := by
  simp [dataStruct, found]

/-- A struct is passed by value exactly when it is register passable. -/
theorem byValueIn_struct (prog : Program) (s : Name) :
    byValueIn prog (.struct s) = (dataStruct prog s).any (·.registerPassable) := by
  simp [byValueIn, Ty.byValue]

/-- A callee that is no internal name of an operation of the model: not an
operation on strings, numbers, hashes, tables, vectors, addresses or the system, not a tuple, a set,
a `None`, an `in` or an `is` call, not a chain of comparisons with no common type, not a call with a misbound keyword, and not one whose
arguments have turns. A name of the source is such a callee. -/
structure OrdinaryCallee (f : Name) : Prop where
  string : stringOp f = none
  inPlace : numInPlaceSig f = none
  library : (hashSig f <|> tableSig f <|> numberSig f <|> inputSig f <|> systemSig f) = none
  tuple : (f == tupleCall || f == dictCall) = false
  address : (f == fromAddress) = false
  none : (f == noneCall) = false
  vector : vectorSig f = Option.none
  isNone : (f == isCall) = false
  isNotNone : (f == isNotCall) = false
  bound : misbinding? f = Option.none
  method : missingInPlace f = Option.none
  met : unmetMethod? f = Option.none
  set : (f == setCall) = false
  within : (f == inCall || f == notInCall) = false
  chain : (f == chainMisfit) = false
  falls : (f == fallsCall) = false
  fault : caseFault? f = Option.none
  turns : f.startsWith "#" = false
  unfit : unfitSig f = Option.none

/-- The struct that an ordinary callee constructs is the one it finds. -/
theorem OrdinaryCallee.struct {f : Name} (h : OrdinaryCallee f) (prog : Program) :
    calleeStruct prog f = findStruct prog f := by
  simp [calleeStruct, h.turns]

/-- No operation on strings has the signature of an ordinary callee. -/
theorem OrdinaryCallee.stringSig {f : Name} (h : OrdinaryCallee f) : stringSig f = Option.none := by
  simp [Check.stringSig, h.string]

/-- A call of a `@fieldwise_init` struct that declares no `__init__` calls
its fieldwise initializer, which takes each field `var`. -/
theorem callSig_fieldwise {prog : Program} {f : Name} {sd : StructDecl} (ordinary : OrdinaryCallee f)
    (found : findStruct prog f = some sd) (init : sd.init = none) (fieldwise : sd.fieldwiseInit = true) :
    callSig prog f = .ok ⟨none, sd.fields.map fun (x, t) => ⟨.owned, x, t⟩, .struct sd.name, none, false⟩ := by
  simp only [callSig, ordinary.stringSig, ordinary.inPlace, ordinary.library, ordinary.tuple, ordinary.address, ordinary.none,
    ordinary.vector, ordinary.isNone, ordinary.isNotNone, ordinary.bound, ordinary.method, ordinary.met,
    ordinary.set, ordinary.within, ordinary.chain, ordinary.falls, ordinary.fault, ordinary.struct, found, init, fieldwise, ite_true, Bool.or_false, Bool.false_eq_true, ite_false]
  rfl

/-- A call of a struct that declares an `__init__` takes its parameters
after `self`. -/
theorem callSig_declaredInit {prog : Program} {f : Name} {sd : StructDecl} {fd : FunDecl}
    (ordinary : OrdinaryCallee f) (found : findStruct prog f = some sd) (init : sd.init = some fd) :
    callSig prog f = .ok ⟨none, fd.params.tail, .struct sd.name, none, false⟩ := by
  simp only [callSig, ordinary.stringSig, ordinary.inPlace, ordinary.library, ordinary.tuple, ordinary.address, ordinary.none,
    ordinary.vector, ordinary.isNone, ordinary.isNotNone, ordinary.bound, ordinary.method, ordinary.met,
    ordinary.set, ordinary.within, ordinary.chain, ordinary.falls, ordinary.fault, ordinary.struct, found, init, Bool.or_false, Bool.false_eq_true, ite_false]
  rfl

theorem funSig_origin (fd : FunDecl) (method : Bool) :
    (funSig fd method).origin = fd.resultOut.elim fd.origin fun _ => none := by
  unfold funSig
  cases fd.resultOut <;> cases method <;> rfl

theorem funSig_generic (fd : FunDecl) (method : Bool) : (funSig fd method).generic = false := by
  unfold funSig
  cases fd.resultOut <;> cases method <;> rfl

/-- The result of a signature is the result type of an `out` parameter that
is the result, and the declared result otherwise. -/
theorem funSig_result (fd : FunDecl) (method : Bool) :
    (funSig fd method).result = fd.resultOut.elim fd.result Param.ty := by
  unfold funSig
  cases fd.resultOut <;> cases method <;> rfl

/-- A function's signature says nothing of its body. -/
theorem funSig_body (fd : FunDecl) (body : List Stmt) (method : Bool) :
    funSig { fd with body } method = funSig fd method := by
  have result : ({ fd with body } : FunDecl).resultOut = fd.resultOut := rfl
  have origins : originParam { fd with body } = originParam fd := rfl
  cases method <;> simp only [funSig, result, origins]

/-- A function with no `out` parameter has none that is its result. -/
theorem resultOut_none {fd : FunDecl} (h : ∀ p ∈ fd.params, p.conv ≠ .out) :
    fd.resultOut = none := by
  unfold FunDecl.resultOut
  rw [List.find?_eq_none]
  intro p mem
  simp [h p mem]

/-- A function whose result refers to no parameter keeps the convention of
each of its parameters. -/
theorem originParam_none {fd : FunDecl} (h : fd.origin = none) (prm : Param) : originParam fd prm = prm := by
  simp [originParam, h]

/-- The non-method signature keeps all the declared parameters when
the result is not passed through an output parameter and refers to none
of them. -/
theorem funSig_params_noOut {fd : FunDecl} (h : ∀ p ∈ fd.params, p.conv ≠ .out) (origin : fd.origin = none) :
    (funSig fd false).params = fd.params := by
  simp [funSig, resultOut_none h, funext (originParam_none origin)]

/-- The signature of a function with no `out` parameter is as declared. -/
theorem funSig_of_noOut {fd : FunDecl} (h : ∀ p ∈ fd.params, p.conv ≠ .out) (method : Bool) :
    (funSig fd method).result = fd.result ∧ (funSig fd method).origin = fd.origin := by
  rw [funSig_result, funSig_origin, resultOut_none h]
  exact ⟨rfl, rfl⟩

/-- A callee that names no method reads no getter late. -/
theorem lateGetter_of_none (prog : Program) {f : Name} (h : calleeMethod f = none) : lateGetter prog f = false := by
  simp [lateGetter, h]

/-- A struct that declares no destructor has no `__deinit__`. -/
theorem deinit_of_declaresDestructor {sd : StructDecl} (h : declaresDestructor sd = false) : sd.deinit = none := by
  simp only [declaresDestructor, Bool.or_eq_false_iff, Option.isSome_eq_false_iff] at h
  exact Option.isNone_iff_eq_none.mp h.1

/-- A field of a struct of the program has its declared type. -/
theorem fieldOf_found {prog : Program} {s f : Name} {sd : StructDecl} {t : Ty} (found : findStruct prog s = some sd)
    (declared : fieldTy sd f = some t) : fieldOf prog (.struct s) f = .ok t := by
  simp [fieldOf, dataStruct_found found, declared]; rfl

/-- Only the length of a list and a field of a struct have a type. -/
theorem fieldOf_ok {prog : Program} {t u : Ty} {f : Name} (h : fieldOf prog t f = .ok u) :
    (∃ e, t = .list e ∧ u = .int) ∨
      ∃ s sd, t = .struct s ∧ dataStruct prog s = some sd ∧ fieldTy sd f = some u := by
  cases t with
  | struct s =>
    simp only [fieldOf] at h
    cases found : dataStruct prog s with
    | none => simp [found] at h
    | some sd =>
      cases declared : fieldTy sd f with
      | none => simp [found, declared] at h
      | some ft =>
        simp only [found, declared] at h
        cases h
        exact .inr ⟨s, sd, rfl, found, declared⟩
  | list e =>
    simp only [fieldOf] at h
    split at h
    · cases h; exact .inl ⟨e, rfl, rfl⟩
    · cases h
  | listIter e traversal =>
    simp only [fieldOf] at h
    split at h <;> simp_all
  | _ => simp [fieldOf] at h

/-- The program declares the struct `sd` under the name `s`. A name that
selects one of several initializers (`overloadIndex`) declares nothing,
though `findStruct` finds the struct with that initializer. -/
def Declares (prog : Program) (s : Name) (sd : StructDecl) : Prop :=
  prog.structs.find? (·.name == s) = some sd

theorem Declares.found {prog : Program} {s : Name} {sd : StructDecl} (h : Declares prog s sd) :
    findStruct prog s = some sd := by
  simp only [findStruct, show prog.structs.find? (·.name == s) = some sd from h]

/-- A declared struct is one of the program's structs. -/
theorem Declares.mem {prog : Program} {s : Name} {sd : StructDecl} (h : Declares prog s sd) : sd ∈ prog.structs :=
  List.mem_of_find?_eq_some h

/-- A struct is declared under its own name. -/
theorem Declares.name {prog : Program} {s : Name} {sd : StructDecl} (h : Declares prog s sd) : sd.name = s := by
  simpa using List.find?_some h

/-- A name declares at most one struct. -/
theorem Declares.unique {prog : Program} {s : Name} {sd sd' : StructDecl} (h : Declares prog s sd)
    (h' : Declares prog s sd') : sd = sd' :=
  Option.some.inj (Eq.trans (Eq.symm h) h')

/-- A name with no index of an overload finds only a declared struct. -/
theorem findStruct_plain {prog : Program} {s : Name} (plain : overloadIndex s = none) {sd : StructDecl} :
    findStruct prog s = some sd ↔ Declares prog s sd := by
  constructor
  · intro found
    unfold Declares
    cases first : prog.structs.find? (·.name == s) with
    | some sd' => simpa [findStruct, first] using found
    | none => simp [findStruct, first, plain] at found
  · exact Declares.found

/-- A struct seen with one of its initializers differs from its declaration
only in the initializer. -/
theorem variant_eq {decl sd : StructDecl} {k : Nat} (h : decl.variant k = some sd) :
    sd = { decl with init := sd.init } := by
  unfold StructDecl.variant at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h

/-- A struct that a name finds is one of the program's structs, but
perhaps for its initializer, which the name may select. -/
theorem findStruct_some {prog : Program} {s : Name} {sd : StructDecl} (found : findStruct prog s = some sd) :
    ∃ decl ∈ prog.structs, sd = { decl with init := sd.init } := by
  unfold findStruct at found
  split at found
  · next first => cases found; exact ⟨sd, List.mem_of_find?_eq_some first, rfl⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨k, _, decl, first, selected⟩ := found
    exact ⟨decl, List.mem_of_find?_eq_some first, variant_eq selected⟩

/-- No struct of the program is a tuple type, and none has a second
initializer, which only a name with an index reaches. -/
structure PlainStructs (prog : Program) : Prop where
  untupled : ∀ sd ∈ prog.structs, isTupleName sd.name = false
  single : ∀ sd ∈ prog.structs, ∀ k, sd.variant k = none

/-- Every name that finds a struct of a program of plain structs is the
name of its declaration. -/
theorem PlainStructs.declares {prog : Program} (plain : PlainStructs prog) {s : Name} {sd : StructDecl}
    (found : findStruct prog s = some sd) : Declares prog s sd := by
  unfold findStruct at found
  split at found
  · next first => cases found; exact first
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨k, _, decl, first, selected⟩ := found
    rw [plain.single decl (List.mem_of_find?_eq_some first) k] at selected
    cases selected

/-- Structs are plain when none is a tuple type, names a method as an
initializer, or asks for a fieldwise initializer beside its own. -/
theorem plainStructs_of {prog : Program}
    (h : ∀ sd ∈ prog.structs, isTupleName sd.name = false ∧
      (sd.methods.all fun fd => !initName fd.name) = true ∧ (sd.fieldwiseInit && sd.init.isSome) = false) :
    PlainStructs prog := by
  refine ⟨fun sd mem => (h sd mem).1, fun sd mem k => ?_⟩
  obtain ⟨-, named, both⟩ := h sd mem
  have none : (sd.methods.find? fun fd => initName fd.name && fd.name == overloadName "__init__" k) = none := by
    rw [List.find?_eq_none]
    intro fd fm
    have := List.all_eq_true.mp named fd fm
    simp only [Bool.not_eq_true'] at this
    simp [this]
  simp [StructDecl.variant, none, Bool.and_assoc, both]

/-- The type that the struct `sd` declares for its field `f`. -/
def declaredTy (sd : StructDecl) (f : Name) : Option Ty :=
  (sd.fields.find? (·.1 == f)).map (·.2)

/-- A declared field has its declared type. -/
theorem fieldTy_declared {sd : StructDecl} {f : Name} {u : Ty} (h : declaredTy sd f = some u) :
    fieldTy sd f = some u := by
  unfold declaredTy at h
  simp [fieldTy, h]

/-- The type of a field of a struct that is no tuple type is the type of
the first declared field of its name. A tuple type gives a type to an index
past its elements too. -/
theorem fieldTy_some {sd : StructDecl} (tuple : isTupleName sd.name = false) {f : Name} {u : Ty} :
    fieldTy sd f = some u ↔ declaredTy sd f = some u := by
  simp [fieldTy, declaredTy, outsideElementTy, tuple, guard, failure]

/-- In a program of plain structs, a field has a type only as a declared
field. -/
theorem PlainStructs.declaredTy {prog : Program} (plain : PlainStructs prog) {s f : Name} {sd : StructDecl} {u : Ty}
    (found : findStruct prog s = some sd) (typed : fieldTy sd f = some u) : Check.declaredTy sd f = some u :=
  (fieldTy_some (plain.untupled sd (plain.declares found).mem)).mp typed

end MojoGrimoire.Check
