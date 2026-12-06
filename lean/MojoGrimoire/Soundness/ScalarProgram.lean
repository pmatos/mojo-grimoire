import MojoGrimoire.Soundness.Statement

/-!
The functions that a call may run in a program of scalar functions. Such
a program declares no struct, so a call runs one of its functions, or,
for a call of `len` when none has that name, the standard library's
`len`. A function takes `Int` and `Bool` parameters by `read`, `var` or `mut` and returns a value
of its result type, never a reference.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- The function that a call of `f` runs in a scalar body: the program
declares no struct, so none has the name `f`, and `f` is one of the
program's functions, with scalar parameters and no origin. -/
structure ScalarCallee (prog : Program) (f : Name) (fd : FunDecl) : Prop where
  noStructs : prog.structs = []
  found : findCallee prog f = some fd
  mem : fd ∈ prog.funs
  params : ∀ prm ∈ fd.params, scalarParam prm = true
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

/-- With no structs, a call whose signature is not found runs no
function of the program. -/
theorem callSig_error {prog : Program} (noStructs : prog.structs = []) {f : Name} {err : CheckError}
    (h : callSig prog f = .error err) : findCallee prog f = none := by
  unfold callSig at h
  cases hc : findCallee prog f with
  | none => rfl
  | some fd =>
    simp only [findStruct_nil noStructs, hc] at h
    exact nomatch h

/-- With no structs, no getter of a struct is read late through a call. -/
theorem lateGetter_nil {prog : Program} (noStructs : prog.structs = []) (f : Name) :
    lateGetter prog f = false := by
  unfold lateGetter
  split
  · simp [findStruct_nil noStructs]
  · rfl

/-- In a program of scalar functions, a call runs one of its functions,
with scalar parameters and no origin. -/
theorem ScalarFunctions.callee {prog : Program} (fragment : ScalarFunctions prog) {f : Name}
    {fd : FunDecl} (found : findCallee prog f = some fd) : ScalarCallee prog f fd := by
  have mem := findCallee_mem fragment.1 found
  obtain ⟨params, origin, _⟩ := scalarFun_parts (fragment.2 fd mem)
  exact ⟨fragment.1, found, mem, params, origin⟩

/-- In a program of scalar functions, a call's signature is that of the
function it runs, which returns no reference. -/
theorem ScalarFunctions.signature {prog : Program} (fragment : ScalarFunctions prog) {f : Name}
    {sig : Signature} (ok : callSig prog f = .ok sig) :
    ∃ fd, ScalarCallee prog f fd ∧ sig = funSig fd false := by
  obtain ⟨fd, found, rfl⟩ := callSig_ok fragment.1 ok
  exact ⟨fd, fragment.callee found, rfl⟩

/-- In a program of scalar functions, a call returns no reference. -/
theorem ScalarFunctions.refFree {prog : Program} (fragment : ScalarFunctions prog) (f : Name) :
    (callSig prog f).toOption.any (·.origin.isSome) = false := by
  cases ok : callSig prog f with
  | error => rfl
  | ok sig =>
    obtain ⟨_, callee, rfl⟩ := fragment.signature ok
    simp [Except.toOption, funSig, callee.origin]

/-- In a program of scalar functions, a function's result is `None`, an
`Int` or a `Bool`. -/
theorem ScalarFunctions.result {prog : Program} (fragment : ScalarFunctions prog) {fd : FunDecl}
    (mem : fd ∈ prog.funs) : fd.result = .noneType ∨ fd.result = .int ∨ fd.result = .bool := by
  have h := fragment.2 fd mem
  simp only [scalarFun, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.1.1.2 with (h | h) | h <;> simp [h]

/-- A scalar parameter is passed by value unless it is `mut`. -/
theorem passedByValue_scalar {prog : Program} {prm : Param} (param : scalarParam prm = true) :
    passedByValue prog prm = !(prm.conv == .mutable) := by
  obtain ⟨conv, ty⟩ := scalarParam_parts param
  rcases conv with h | h | h <;> rcases ty with t | t <;>
    simp [passedByValue, byValueIn, Ty.byValue, h, t]

/-- A scalar parameter that is not `mut` is passed by value. -/
theorem passedByValue_byValue {prog : Program} {prm : Param} (param : scalarParam prm = true)
    (conv : prm.conv ≠ .mutable) : passedByValue prog prm = true := by
  simp [passedByValue_scalar param, conv]

end MojoGrimoire.Soundness
