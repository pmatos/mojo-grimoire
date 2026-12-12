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

/-- A struct is passed by value exactly when it is register passable. -/
theorem byValueIn_struct (prog : Program) (s : Name) :
    byValueIn prog (.struct s) = (findStruct prog s).any (·.registerPassable) := by
  simp [byValueIn, Ty.byValue]

/-- A call of a `@fieldwise_init` struct that declares no `__init__` calls
its fieldwise initializer, which takes each field `var`. -/
theorem callSig_fieldwise {prog : Program} {f : Name} {sd : StructDecl} (found : findStruct prog f = some sd)
    (init : sd.init = none) (fieldwise : sd.fieldwiseInit = true) :
    callSig prog f = .ok ⟨none, sd.fields.map fun (x, t) => ⟨.owned, x, t⟩, .struct f, none, false⟩ := by
  simp only [callSig, found, init, fieldwise, ite_true]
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
  cases method <;> simp [funSig, FunDecl.resultOut]

/-- A function with no `out` parameter has none that is its result. -/
theorem resultOut_none {fd : FunDecl} (h : ∀ p ∈ fd.params, p.conv ≠ .out) :
    fd.resultOut = none := by
  unfold FunDecl.resultOut
  rw [List.find?_eq_none]
  intro p mem
  simp [h p mem]

/-- The non-method signature keeps all the declared parameters when
the result is not passed through an output parameter. -/
theorem funSig_params_noOut {fd : FunDecl} (h : ∀ p ∈ fd.params, p.conv ≠ .out) :
    (funSig fd false).params = fd.params := by
  simp [funSig, resultOut_none h]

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
  simp [fieldOf, found, declared]; rfl

/-- Only a field that a struct of the program declares has a type. -/
theorem fieldOf_ok {prog : Program} {t u : Ty} {f : Name} (h : fieldOf prog t f = .ok u) :
    ∃ s sd, t = .struct s ∧ findStruct prog s = some sd ∧ fieldTy sd f = some u := by
  cases t with
  | struct s =>
    simp only [fieldOf] at h
    cases found : findStruct prog s with
    | none => simp [found] at h
    | some sd =>
      cases declared : fieldTy sd f with
      | none => simp [found, declared] at h
      | some ft =>
        simp only [found, declared] at h
        cases h
        exact ⟨s, sd, rfl, found, declared⟩
  | _ => simp [fieldOf] at h

/-- A struct that a name finds is one of the program's structs, and has
that name. -/
theorem findStruct_some {prog : Program} {s : Name} {sd : StructDecl} (found : findStruct prog s = some sd) :
    sd ∈ prog.structs ∧ sd.name = s := by
  unfold findStruct at found
  exact ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

/-- The type of a field is the type of the first declared field of its name. -/
theorem fieldTy_some {sd : StructDecl} {f : Name} {u : Ty} :
    fieldTy sd f = some u ↔ (sd.fields.find? (·.1 == f)).map (·.2) = some u := by
  unfold fieldTy
  exact Iff.rfl

/-- A type that a variable may have names no struct that the program does
not declare: `unknownTyName` finds none in it. -/
theorem unknownTyName_eq_none_of_declarable (prog : Program) (t : Ty) :
    declarableTy prog t = true → unknownTyName prog t = none := by
  induction t with
  | int | bool | noneType => intro _; rfl
  | str | unknown => intro h; simp [declarableTy, validTy, elemBase] at h
  | struct s =>
    intro h
    by_cases hs : (findStruct prog s).isSome
    · simp [unknownTyName, hs]
    · simp [declarableTy, validTy, elemBase, hs] at h
  | list t ih => intro h; exact ih (by simpa [declarableTy, validTy, elemBase] using h)
  | array t _ ih => intro h; exact ih (by simpa [declarableTy, validTy, elemBase] using h)

/-- A type names the same declarations in two programs that declare the
same struct names. -/
theorem unknownTyName_names (p q : Program)
    (names : p.structs.map StructDecl.name = q.structs.map StructDecl.name) (t : Ty) :
    unknownTyName p t = unknownTyName q t := by
  have named (r : Program) (n : Name) :
      (findStruct r n).isSome = (r.structs.map StructDecl.name).contains n := by
    apply Bool.eq_iff_iff.mpr
    simp [findStruct, List.isSome_find?]
  induction t with
  | struct s => simp only [unknownTyName, named, names]
  | list t ih | array t _ ih => exact ih
  | _ => rfl

/-- The error of a name in a type is the same in two programs that declare
the same struct names. -/
theorem typeNameError_names (p q : Program)
    (names : p.structs.map StructDecl.name = q.structs.map StructDecl.name) (t : Ty) :
    typeNameError p t = typeNameError q t := by
  simp only [typeNameError]
  cases t.hidden with
  | none => simp only [unknownTyName_names p q names]
  | some x => rfl

/-- The error of a type that no value may have is the same in two programs
that declare the same struct names. -/
theorem typeError_names (p q : Program)
    (names : p.structs.map StructDecl.name = q.structs.map StructDecl.name) (t : Ty) :
    typeError p t = typeError q t := by
  simp only [typeError, typeNameError_names p q names]

end MojoGrimoire.Check
