import MojoGrimoireProofs.Soundness.Ended.Printing
import MojoGrimoireProofs.Soundness.Ended.ListLiterals

/-!
The functions of a program without its ends.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog]

theorem find_map {α : Type} {f : α → α} {p : α → Bool} (same : ∀ a, p (f a) = p a) (xs : List α) :
    (xs.map f).find? p = (xs.find? p).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.find?_cons, List.find?_cons, same, ih]; cases p x <;> rfl

omit [NoCopies q] in
theorem strip_findStruct (s : Name) (no : findStruct q s = none) : findStruct (stripProgram q) s = none := by
  unfold findStruct at no ⊢
  have find (n : Name) : (stripProgram q).structs.find? (·.name == n) = (q.structs.find? (·.name == n)).map stripStruct :=
    find_map (f := stripStruct) (fun _ => rfl) q.structs
  rw [find]
  cases e : q.structs.find? (·.name == s) with
  | some sd => rw [e] at no; cases no
  | none =>
    rw [e] at no
    simp only [Option.map_none] at no ⊢
    cases o : overloadIndex s with
    | none => rfl
    | some k =>
      rw [o] at no
      simp only [Option.bind_eq_bind, Option.bind_some] at no ⊢
      rw [find]
      cases e' : q.structs.find? (·.name == baseName s) with
      | none => rfl
      | some sd =>
        rw [e'] at no
        simp only [Option.map_some, Option.bind_some] at no ⊢
        unfold StructDecl.variant at no ⊢
        have methods : (stripStruct sd).methods = sd.methods.map stripFun := rfl
        rw [methods, find_map (f := stripFun) fun _ => rfl]
        split at no
        · cases no
        · rename_i e
          rw [e]
          have inits : (stripStruct sd).earlierInits = sd.earlierInits := rfl
          have init : (stripStruct sd).init = sd.init.map stripFun := rfl
          have wise : (stripStruct sd).fieldwiseInit = sd.fieldwiseInit := rfl
          simp only [Option.map_none, inits, init, wise, Option.isSome_map]
          split at no
          · cases no
          · rename_i c; rw [ite_eq_right c]

omit [NoCopies q] in
theorem strip_calleeStruct {f : Name} (no : calleeStruct q f = none) : calleeStruct (stripProgram q) f = none := by
  unfold calleeStruct at no ⊢
  split at no
  · rename_i c; rw [ite_eq_left c]; exact strip_findStruct f no
  · rename_i c; rw [ite_eq_right c]
    simp only [Option.map_eq_none_iff] at no ⊢
    exact strip_findStruct _ no

omit [NoCopies q] in
theorem strip_findFun (f : Name) : findFun (stripProgram q) f = (findFun q f).map stripFun := by
  unfold findFun
  have find (n : Name) : (stripProgram q).funs.find? (·.name == n) = (q.funs.find? (·.name == n)).map stripFun :=
    find_map (f := stripFun) (fun _ => rfl) q.funs
  rw [find]
  cases q.funs.find? (·.name == f) with
  | some fd => rfl
  | none =>
    simp only [Option.map_none]
    split
    · rfl
    · rw [find]
      cases q.funs.find? _ with
      | none => rfl
      | some fd =>
        change some (turnedDecl _ (stripFun fd)) = some (stripFun (turnedDecl _ fd))
        unfold turnedDecl
        split <;> rfl

omit [NoCopies q] in
theorem findFun_mem {f : Name} (turns : (calleeTurns f).1 = []) {fd : FunDecl} (k : findFun q f = some fd) : fd ∈ q.funs := by
  unfold findFun at k
  cases e : q.funs.find? (·.name == f) with
  | some g => rw [e] at k; cases k; exact List.mem_of_find?_eq_some e
  | none =>
    rw [e] at k
    split at k
    · cases k
    · replace k : (q.funs.find? (·.name == (calleeTurns f).2)).map (turnedDecl (calleeTurns f).1) = some fd := k
      rw [turns] at k
      obtain ⟨g, m, rfl⟩ := Option.map_eq_some_iff.mp (show (q.funs.find? (·.name == (calleeTurns f).2)).map
          (turnedDecl []) = some fd from k)
      exact List.mem_of_find?_eq_some m

omit [NoCopies q] in
theorem strip_plain {f : Name} (k : plainCallee q f = true) : plainCallee (stripProgram q) f = true := by
  simp only [plainCallee, Bool.and_eq_true] at k ⊢
  refine ⟨⟨⟨⟨?_, k.1.1.1.2⟩, k.1.1.2⟩, k.1.2⟩, k.2⟩
  simpa using strip_calleeStruct (by simpa using k.1.1.1.1)

end MojoGrimoire.Soundness.Ended
