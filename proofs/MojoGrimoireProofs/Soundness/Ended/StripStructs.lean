import MojoGrimoireProofs.Soundness.Ended.Check

/-!
The plain structs of a program, which are those of the program without its ends too.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {q : Program} {c : Name} {sd : StructDecl}

theorem find_map {α : Type} {f : α → α} {p : α → Bool} (same : ∀ a, p (f a) = p a) (xs : List α) :
    (xs.map f).find? p = (xs.find? p).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.find?_cons, List.find?_cons, same, ih]; cases p x <;> rfl

theorem plain_parts (k : plainStruct q c = some sd) : q.structs.find? (·.name == c) = some sd ∧
    sd.deinit = none ∧ sd.copyInit = none ∧ sd.moveInit = none ∧ sd.registerPassable = false ∧
    c.endsWith "}" = false := by
  obtain ⟨k, is⟩ := Option.filter_eq_some_iff.mp k
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at is
  exact ⟨k, is.1.1.1.1, is.1.1.1.2, is.1.1.2, is.1.2, is.2⟩

theorem plain_found (k : plainStruct q c = some sd) : findStruct q c = some sd := by
  unfold findStruct
  have own : heldStruct c = c := by unfold heldStruct; rw [(plain_parts k).2.2.2.2.2]; rfl
  simp only [own, (plain_parts k).1]

theorem plain_name (k : plainStruct q c = some sd) : sd.name = c := by
  simpa using List.find?_some (plain_parts k).1

theorem plain_reg (k : plainStruct q c = some sd) : sd.registerPassable = false := (plain_parts k).2.2.2.2.1

theorem plain_data (k : plainStruct q c = some sd) : dataStruct q c = some sd := by
  unfold dataStruct; rw [plain_found k]; rfl

theorem strip_plainStruct (k : plainStruct q c = some sd) : plainStruct (stripProgram q) c = some (stripStruct sd) := by
  obtain ⟨found, d, co, mo, reg, own⟩ := plain_parts k
  have method (n : Name) : (stripStruct sd).methods.find? (·.name == n) = (sd.methods.find? (·.name == n)).map stripFun :=
    find_map (f := stripFun) (fun _ => rfl) sd.methods
  refine Option.filter_eq_some_iff.mpr ⟨?_, ?_⟩
  · have := find_map (f := stripStruct) (p := (·.name == c)) (fun _ => rfl) q.structs
    rw [found] at this
    exact this
  · unfold StructDecl.copyInit at co
    unfold StructDecl.moveInit at mo
    unfold StructDecl.copyInit StructDecl.moveInit
    rw [method, method, co, mo]
    simp [stripStruct, d, reg, own]

theorem structParts_plain {p : Parts} (k : structParts q c = some p) :
    ∃ sd, plainStruct q c = some sd ∧ fieldParts (partsOf q q.structs.length) c sd.fields = some p := by
  unfold structParts at k
  rw [partsOf] at k
  exact Option.bind_eq_some_iff.mp k

end MojoGrimoire.Soundness.Ended
