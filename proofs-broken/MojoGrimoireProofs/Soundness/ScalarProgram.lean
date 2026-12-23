import MojoGrimoireProofs.Soundness.StructFragment

/-!
The functions that a call may run in a program of the fragment of list
locals. No
call in a function body of such a program runs code of a struct
(`structFree`), so a call
runs one of its functions, or, for a call of `len` when none has that
name, the standard library's `len`. A function takes `Int` and `Bool`
parameters by `read`, `var` or `mut` and returns a value of its result
type, never a reference.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A call that runs no code of a struct names no struct. -/
theorem findStruct_free {prog : Program} {f : Name} (free : structFree prog f = true) :
    findStruct prog f = .none := by
  simpa [structFree] using (Bool.and_eq_true_iff.mp free).1

/-- The callee of a call that runs no code of a struct is one of the
program's functions. -/
theorem findCallee_mem {prog : Program} {f : Name} (free : structFree prog f = true) {fd : FunDecl}
    (found : findCallee prog f = some fd) : fd ∈ prog.funs := by
  unfold findCallee at found
  cases hf : findFun prog f with
  | some g =>
    rw [hf] at found
    cases found
    exact List.mem_of_find?_eq_some hf
  | none =>
    rw [hf] at found
    split at found
    · simp_all
    · rename_i h
      simp [methodStruct_free free h] at found
    · simp at found

/-- A call that runs no code of a struct has the signature of the function
it runs. -/
theorem callSig_ok {prog : Program} {f : Name} (free : structFree prog f = true) {sig : Signature}
    (ok : callSig prog f = .ok sig) : ∃ fd, findCallee prog f = some fd ∧ sig = funSig fd false := by
  unfold callSig at ok
  cases hc : findCallee prog f with
  | some fd =>
    simp only [findStruct_free free, hc] at ok
    cases ok
    exact ⟨fd, rfl, rfl⟩
  | none =>
    simp only [findStruct_free free, hc] at ok
    split at ok
    · exact nomatch ok
    · split at ok
      · exact nomatch ok
      · split at ok <;> exact nomatch ok

/-- A call that runs no code of a struct and whose signature is not found
runs no function of the program. -/
theorem callSig_error {prog : Program} {f : Name} (free : structFree prog f = true) {err : CheckError}
    (h : callSig prog f = .error err) : findCallee prog f = none := by
  unfold callSig at h
  cases hc : findCallee prog f with
  | none => rfl
  | some fd =>
    simp only [findStruct_free free, hc] at h
    exact nomatch h

/-- Given the selected ordinary function, its signature is determined. -/
theorem callSig_of_found {prog : Program} {f : Name} {fd : FunDecl}
    (free : structFree prog f = true) (found : findCallee prog f = some fd) :
    callSig prog f = .ok (funSig fd false) := by
  cases sig : callSig prog f with
  | error err => exact absurd ((callSig_error free sig).symm.trans found) (by simp)
  | ok s =>
    obtain ⟨fd', selected, rfl⟩ := callSig_ok free sig
    cases Option.some.inj (selected.symm.trans found)
    rfl

/-- A call that runs no code of a struct reads no getter late. -/
theorem lateGetter_free {prog : Program} {f : Name} (free : structFree prog f = true) :
    lateGetter prog f = false := by
  unfold lateGetter
  split
  · rename_i s h
    simp [methodStruct_free free h]
  · rfl

/-- In a program of the fragment, a call that runs no code of a struct
runs one of its functions, with scalar parameters and no origin. -/
theorem OpFunctions.callee {prog : Program} (fragment : OpFunctions prog) {f : Name}
    (free : structFree prog f = true) {fd : FunDecl} (found : findCallee prog f = some fd) :
    ScalarCallee prog f fd := by
  have mem := findCallee_mem free found
  obtain ⟨params, -, origin, -⟩ := opFun_parts (fragment.2 fd mem)
  exact ⟨free, found, mem, params, origin⟩

/-- In a program of the fragment, the signature of a call that runs no
code of a struct is that of the function it runs, which returns no
reference. -/
theorem OpFunctions.signature {prog : Program} (fragment : OpFunctions prog) {f : Name}
    (free : structFree prog f = true) {sig : Signature} (ok : callSig prog f = .ok sig) :
    ∃ fd, ScalarCallee prog f fd ∧ sig = funSig fd false := by
  obtain ⟨fd, found, rfl⟩ := callSig_ok free ok
  exact ⟨fd, fragment.callee free found, rfl⟩

end MojoGrimoire.Soundness
