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

/-- A call of a `@fieldwise_init` struct that declares no `__init__` calls
its fieldwise initializer, which takes each field `var`. -/
theorem callSig_fieldwise {prog : Program} {f : Name} {sd : StructDecl} (found : findStruct prog f = some sd)
    (init : sd.init = none) (fieldwise : sd.fieldwiseInit = true) :
    callSig prog f = .ok ⟨none, sd.fields.map fun (x, t) => ⟨.owned, x, t⟩, .struct f, none, false⟩ := by
  simp only [callSig, found, init, fieldwise, ite_true]
  rfl

/-- The non-method signature keeps all the declared parameters when
the result is not passed through an output parameter. -/
theorem funSig_params_noOut {fd : FunDecl} (h : ∀ p ∈ fd.params, p.conv ≠ .out) :
    (funSig fd false).params = fd.params := by
  simp [funSig, resultOut_none h]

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
