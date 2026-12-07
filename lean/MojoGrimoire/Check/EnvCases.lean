import MojoGrimoire.Check.Env

/-!
What the lookups of a program's tables give, for proofs that use them. A
struct that a name finds is one of the program's structs, under that name,
and the type of a field is the type of the first declared field of that
name.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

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

end MojoGrimoire.Check
