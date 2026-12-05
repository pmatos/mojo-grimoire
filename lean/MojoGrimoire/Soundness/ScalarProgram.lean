import MojoGrimoire.Soundness.Statement

/-!
The functions that a call with no arguments may run in a program of
scalar functions. Such a program declares no struct, so a call runs one of
its functions, which takes no parameters and returns a value of its result
type, never a reference.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- The function that a call `f()` with no arguments runs in a scalar
body: no struct has the name `f`, no getter is read late through it, and
`f` is one of the program's functions, with no parameters and no origin. -/
structure ScalarCallee (prog : Program) (f : Name) (fd : FunDecl) : Prop where
  noStruct : findStruct prog f = none
  notLate : lateGetter prog f = false
  found : findCallee prog f = some fd
  mem : fd ∈ prog.funs
  params : fd.params = []
  origin : fd.origin = none

/-- A program with no structs declares no struct of any name. -/
theorem findStruct_nil {prog : Program} (noStructs : prog.structs = []) (s : Name) :
    findStruct prog s = .none := by
  simp [findStruct, noStructs]

/-- With no structs, the callee of a call is one of the program's functions. -/
theorem findCallee_mem {prog : Program} (noStructs : prog.structs = []) {f : Name} {fd : FunDecl}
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
    · simp [findStruct_nil noStructs] at found
    · simp at found

/-- With no structs, a call's signature is that of the function it runs. -/
theorem callSig_ok {prog : Program} (noStructs : prog.structs = []) {f : Name} {sig : Signature}
    (ok : callSig prog f = .ok sig) : ∃ fd, findCallee prog f = some fd ∧ sig = funSig fd false := by
  unfold callSig at ok
  cases hc : findCallee prog f with
  | some fd =>
    simp only [findStruct_nil noStructs, hc] at ok
    cases ok
    exact ⟨fd, rfl, rfl⟩
  | none =>
    simp only [findStruct_nil noStructs, hc] at ok
    split at ok <;> exact nomatch ok

/-- In a program of scalar functions, the function that a call runs takes
no parameters and returns no reference. -/
theorem ScalarFunctions.callees {prog : Program} (fragment : ScalarFunctions prog) {f : Name} :
    ∀ fd, findCallee prog f = some fd → fd.params = [] ∧ fd.origin = none := by
  intro fd found
  obtain ⟨params, origin, _⟩ := scalarFun_parts (fragment.2 fd (findCallee_mem fragment.1 found))
  exact ⟨params, origin⟩

/-- With no structs, no getter of a struct is read late through a call. -/
theorem lateGetter_nil {prog : Program} (noStructs : prog.structs = []) (f : Name) :
    lateGetter prog f = false := by
  unfold lateGetter
  split
  · simp [findStruct_nil noStructs]
  · rfl

/-- In a program of scalar functions, a call with no arguments runs one
of its functions, with no parameters and no origin. -/
theorem ScalarFunctions.callee {prog : Program} (fragment : ScalarFunctions prog) {f : Name}
    {fd : FunDecl} (found : findCallee prog f = some fd) : ScalarCallee prog f fd :=
  ⟨findStruct_nil fragment.1 f, lateGetter_nil fragment.1 f, found, findCallee_mem fragment.1 found,
    (fragment.callees fd found).1, (fragment.callees fd found).2⟩

/-- In a program of scalar functions, a call's signature has no parameters
and no origin. -/
theorem ScalarFunctions.signature {prog : Program} (fragment : ScalarFunctions prog) {f : Name}
    {sig : Signature} (ok : callSig prog f = .ok sig) :
    ∃ fd, findCallee prog f = some fd ∧ sig = funSig fd false ∧ sig.params = [] ∧ sig.origin = none ∧
      sig.result = fd.result := by
  obtain ⟨fd, found, rfl⟩ := callSig_ok fragment.1 ok
  obtain ⟨params, origin⟩ := fragment.callees fd found
  exact ⟨fd, found, rfl, by simp [funSig, params], by simp [funSig, origin], by simp [funSig]⟩

/-- In a program of scalar functions, a call returns no reference. -/
theorem ScalarFunctions.refFree {prog : Program} (fragment : ScalarFunctions prog) (f : Name) :
    (callSig prog f).toOption.any (·.origin.isSome) = false := by
  cases ok : callSig prog f with
  | error => rfl
  | ok sig =>
    obtain ⟨_, _, _, _, origin, _⟩ := fragment.signature ok
    simp [Except.toOption, origin]

/-- In a program of scalar functions, a function's result is `None`, an
`Int` or a `Bool`. -/
theorem ScalarFunctions.result {prog : Program} (fragment : ScalarFunctions prog) {fd : FunDecl}
    (mem : fd ∈ prog.funs) : fd.result = .noneType ∨ fd.result = .int ∨ fd.result = .bool := by
  have h := fragment.2 fd mem
  simp only [scalarFun, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.1.1.2 with (h | h) | h <;> simp [h]

end MojoGrimoire.Soundness
