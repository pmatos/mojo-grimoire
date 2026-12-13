import MojoGrimoire.Soundness.StructFragment

/-!
An ordinary call runs a function declared in the program, without
invoking a method or constructing a struct. The signature has no
reference result. The parameter rule distinguishes calls that can
borrow mutable field paths from calls restricted to scalar roots.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- The function that a call of `f` runs in a scalar body: the call runs no
code of a struct, so no struct has the name `f`, and `f` is one of the
program's functions, with parameters meeting the given rule and no origin. -/
structure ScalarCalleeAt (param : Program → Param → Prop) (prog : Program) (f : Name) (fd : FunDecl) : Prop where
  free : structFree prog f = true
  found : findCallee prog f = some fd
  mem : fd ∈ prog.funs
  params : ∀ prm ∈ fd.params, param prog prm
  origin : fd.origin = none

/-- The parameter types of ordinary calls without mutable fields. -/
def RootParam (prog : Program) (prm : Param) : Prop :=
  scalarParam prm = true ∨ structParam prog prm = true

abbrev ScalarCallee := ScalarCalleeAt RootParam

/-- The calls of a list of expressions run no code of a struct when those
of each expression run none. -/
theorem callsFreeArgs_eq_all (prog : Program) (args : List Expr) :
    callsFreeArgs prog args = args.all (callsFree prog) := by
  induction args with
  | nil => rfl
  | cons a rest ih => simp [callsFreeArgs, ih]

/-- Each argument of a list whose calls run no code of a struct has the
same property. -/
theorem callsFreeArgs_mem {prog : Program} {args : List Expr} (h : callsFreeArgs prog args = true)
    {a : Expr} (mem : a ∈ args) : callsFree prog a = true := by
  rw [callsFreeArgs_eq_all, List.all_eq_true] at h
  exact h a mem

/-- A call whose calls run no code of a struct runs none itself, and nor do
the calls in its arguments. -/
theorem callsFree_call {prog : Program} {f : Name} {args : List Expr}
    (h : callsFree prog (.call f args) = true) :
    structFree prog f = true ∧ ∀ a ∈ args, callsFree prog a = true := by
  simp only [callsFree, Bool.and_eq_true] at h
  exact ⟨h.1, fun _ mem => callsFreeArgs_mem h.2 mem⟩

/-- A call that runs no code of a struct names no struct. -/
theorem findStruct_free {prog : Program} {f : Name} (free : structFree prog f = true) :
    findStruct prog f = .none := by
  simpa [structFree] using (Bool.and_eq_true_iff.mp free).1

/-- A call that runs no code of a struct names no method of a struct. -/
theorem methodStruct_free {prog : Program} {f s m : Name} {r : Bool} (free : structFree prog f = true)
    (h : calleeMethod f = some (s, m, r)) : findStruct prog s = .none := by
  have := (Bool.and_eq_true_iff.mp free).2
  simpa [h] using this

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

/-- In a program of the fragment, a function's result is `None`, an
`Int` or a `Bool`. -/
theorem OpFunctions.result {prog : Program} (fragment : OpFunctions prog) {fd : FunDecl}
    (mem : fd ∈ prog.funs) : fd.result = .noneType ∨ fd.result = .int ∨ fd.result = .bool :=
  (opFun_parts (fragment.2 fd mem)).2.2.2.1

/-- A function of the scalar fragment has no `out` parameter. -/
theorem ScalarCallee.noOut {prog : Program} {f : Name} {fd : FunDecl} (callee : ScalarCallee prog f fd) :
    ∀ prm ∈ fd.params, prm.conv ≠ .out := by
  intro prm mem
  rcases callee.params prm mem with h | h
  · obtain ⟨conv, -⟩ := scalarParam_parts h
    intro hout
    rw [hout] at conv
    rcases conv with c | c | c <;> cases c
  · simp only [structParam, Bool.and_eq_true] at h
    intro hout
    rw [hout] at h
    cases h.1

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
