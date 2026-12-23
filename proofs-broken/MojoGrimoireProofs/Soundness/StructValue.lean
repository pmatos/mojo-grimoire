import MojoGrimoireProofs.Soundness.Execution
import MojoGrimoireProofs.Soundness.ScalarOperators
import MojoGrimoireProofs.Check.EnvCases

/-!
The whole values of the struct fragment: an `Int`, a `Bool`, or a struct
of the program with each of its declared fields, in order, holding a whole
value of the field's type. A whole value can be read and holds something. A path of fields of a struct type leads to
a whole value of the type it reaches.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The struct a program finds is one of its structs, under the name it was
found by. -/
theorem findStruct_mem {prog : Program} {s : Name} {sd : StructDecl} (found : findStruct prog s = some sd) :
    sd ∈ prog.structs ∧ sd.name = s := by
  have mem := List.mem_of_find?_eq_some found
  have name := List.find?_some found
  exact ⟨mem, by simpa using name⟩

/-- Following a path of fields from a whole value reaches a whole value of
the type the path leads to. -/
theorem WholeValue.get {prog : Program} {t u : Ty} {path : List Step} (typed : FieldPath prog t path u) :
    {v : Value} → WholeValue prog t v → ∃ w, v.get path = some w ∧ WholeValue prog u w := by
  induction typed with
  | nil => intro v h; exact ⟨v, rfl, h⟩
  | @field s sd f t u rest found declared tail ih =>
    intro v h
    cases h with
    | scalar typed => cases typed
    | struct found' fields =>
      rw [found] at found'
      cases found'
      obtain ⟨w, look, whole⟩ := fields.lookup declared
      obtain ⟨w', get, whole'⟩ := ih whole
      exact ⟨w', by simp [Value.get, look, get], whole'⟩

end MojoGrimoire.Soundness
