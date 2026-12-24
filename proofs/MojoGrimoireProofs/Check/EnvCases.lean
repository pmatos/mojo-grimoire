import MojoGrimoireProofs.Check.OrdinaryCallee
import MojoGrimoire.Interp.Loop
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
initializer, which only a name with an index reaches. No parameter has the
name of the mark that a body puts in front of its variables. The program is
one file and declares no generic function, no copy initializer and no move
initializer. A field of a struct type holds a struct of the program. -/
structure PlainStructs (prog : Program) : Prop where
  untupled : ∀ sd ∈ prog.structs, isTupleName sd.name = false
  single : ∀ sd ∈ prog.structs, ∀ k, sd.variant k = none
  unmarkedFun : ∀ fd ∈ prog.funs, ∀ p ∈ fd.params, p.name ≠ Interp.frameMark.1
  unmarkedInit : ∀ sd ∈ prog.structs, ∀ fd, sd.init = some fd → ∀ p ∈ fd.params, p.name ≠ Interp.frameMark.1
  oneFile : prog.mark = ""
  concrete : prog.generics = []
  noInits : ∀ sd ∈ prog.structs, sd.copyInit = none ∧ sd.moveInit = none
  known : ∀ sd ∈ prog.structs, ∀ f s, (f, .struct s) ∈ sd.fields → (findStruct prog s).isSome = true

/-- Whether a function declared so names no type of errors: it raises none, or
those of Mojo's `Error`. -/
def namesNoError : Raising → Bool
  | .error t => t == neverType
  | _ => true

/-- No function, initializer or method of the program names the type of its errors
(`raises X`). -/
def PlainErrors (prog : Program) : Prop :=
  (∀ fd ∈ prog.funs, namesNoError fd.raises = true) ∧
    ∀ sd ∈ prog.structs, sd.init.all (namesNoError ·.raises) = true ∧ ∀ fd ∈ sd.methods, namesNoError fd.raises = true

instance (prog : Program) : Decidable (PlainErrors prog) := by
  unfold PlainErrors
  infer_instance

/-- A program without generic functions has no instances of them. -/
theorem PlainStructs.notInstance {prog : Program} (plain : PlainStructs prog) (f : Name) :
    isInstance prog f = false := by
  unfold isInstance
  rw [plain.concrete]
  cases decodeInstance f <;> simp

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

/-- The fields of a struct of the program are no values of the names of types,
if no struct is the type of one. -/
theorem PlainStructs.noTypeValues {prog : Program} (plain : PlainStructs prog)
    (names : ∀ sd ∈ prog.structs, typeValue? sd.name = none) {sd : StructDecl} (mem : sd ∈ prog.structs) :
    ∀ d ∈ sd.fields, isTypeValueTy d.2 = false := by
  rintro ⟨f, t⟩ field
  cases t with
  | struct s =>
    obtain ⟨sd', found⟩ := Option.isSome_iff_exists.mp (plain.known sd mem f s field)
    have declared := plain.declares found
    have none := names sd' declared.mem
    rw [declared.name] at none
    simp [isTypeValueTy, typeValueOf?, none]
  | _ => rfl

/-- Structs are plain when none is a tuple type, names a method as an
initializer, or asks for a fieldwise initializer beside its own. -/
theorem plainStructs_of {prog : Program}
    (h : ∀ sd ∈ prog.structs, isTupleName sd.name = false ∧
      (sd.methods.all fun fd => !initName fd.name) = true ∧ (sd.fieldwiseInit && sd.init.isSome) = false)
    (funs : ∀ fd ∈ prog.funs, ∀ p ∈ fd.params, p.name ≠ Interp.frameMark.1)
    (inits : ∀ sd ∈ prog.structs, ∀ fd, sd.init = some fd → ∀ p ∈ fd.params, p.name ≠ Interp.frameMark.1)
    (oneFile : prog.mark = "") (concrete : prog.generics = [])
    (known : ∀ sd ∈ prog.structs, ∀ f s, (f, .struct s) ∈ sd.fields → (findStruct prog s).isSome = true) :
    PlainStructs prog := by
  refine ⟨fun sd mem => (h sd mem).1, fun sd mem k => ?_, funs, inits, oneFile, concrete, fun sd mem => ?_, known⟩
  case refine_2 =>
    have named := List.all_eq_true.mp (h sd mem).2.1
    constructor <;> refine List.find?_eq_none.mpr fun fd fm same => ?_ <;>
      simpa [initName, eq_of_beq same] using named fd fm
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
