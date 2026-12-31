import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Core.Quick.Lookup

/-!
The struct of a name, as a run finds it: by the tables of the program
(`MojoGrimoire.Core.Index`) in place of a search. The theorems let the
compiled code use these functions in place of `findStruct`, `calleeStruct`,
`dataStruct`, `errorTy` and `nameKind`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- `findStruct`, for a run. -/
def quickFindStruct (prog : Program) (s : Name) : Option StructDecl :=
  let s := heldStruct s
  match structNamed prog s with
  | some sd => some sd
  | none => do
    let k ← overloadIndex s
    (← structNamed prog (baseName s)).variant k

@[csimp] theorem findStruct_eq_quickFindStruct : findStruct = quickFindStruct := by
  funext prog s
  simp only [findStruct, quickFindStruct, structNamed_eq]
  cases prog.structs.find? (·.name == heldStruct s) <;> rfl

/-- `calleeStruct`, for a run. -/
def quickCalleeStruct (prog : Program) (f : Name) : Option StructDecl :=
  if !f.startsWith "#" then findStruct prog f else
    let (ts, g) := calleeTurns f
    (findStruct prog g).map fun sd => match sd.init with
      | some fd => { sd with init := some { fd with params := inText (turnsAfter 1 ts) fd.params } }
      | none => { sd with fields := inText ts sd.fields }

@[csimp] theorem calleeStruct_eq_quickCalleeStruct : calleeStruct = quickCalleeStruct := rfl

/-- `dataStruct`, for a run. -/
def quickDataStruct (prog : Program) (s : Name) : Option StructDecl :=
  findStruct prog s <|> (rangeType? (.struct s)).map (·.decl)

@[csimp] theorem dataStruct_eq_quickDataStruct : dataStruct = quickDataStruct := rfl

/-- `errorTy`, for a run. -/
def quickErrorTy (prog : Program) : Ty :=
  .struct (if (findStruct prog "Error").isSome then "Error$builtin" else "Error")

@[csimp] theorem errorTy_eq_quickErrorTy : errorTy = quickErrorTy := rfl

/-- Whether the program has a function named `f`. -/
def hasFun (prog : Program) (f : Name) : Bool := (funNamed prog f).isSome

theorem hasFun_eq (prog : Program) (f : Name) : hasFun prog f = prog.funs.any (·.name == f) := by
  rw [hasFun, funNamed_eq, Bool.eq_iff_iff]
  simp

/-- `nameKind`, for a run. -/
def quickNameKind (prog : Program) (s : Name) : NameKind :=
  if Ty.struct s == errorTy prog || .struct s == foreignText then .type else
  match findStruct prog s with
  | some sd => if sd.trait then .trait else .type
  | none =>
    if (dataStruct prog s).isSome then .type
    else if hasFun prog (overloadName s 1) then .overloaded
    else if hasFun prog s then .function
    else if preludeTraits.contains s then .trait
    else if preludeGenerics.contains s || collectionGenerics.contains s then .generic
    else if preludeValues.contains s then .value
    else if preludeOverloaded.contains s then .overloaded
    else if preludeFunctions.contains s then .function
    else if preludeDynamic.contains s then .dynamic
    else if preludeTypes.contains s then .type
    else if isOpenFunction s then (if isThinText s then .type else .trait)
    else .unknown

@[csimp] theorem nameKind_eq_quickNameKind : nameKind = quickNameKind := by
  funext prog s
  simp only [nameKind, quickNameKind, hasFun_eq]
  cases findStruct prog s <;> rfl

end MojoGrimoire.Check
