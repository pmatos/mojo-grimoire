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

/-- The function that a call of `f` runs in a scalar body: the call runs no
code of a struct, so no struct has the name `f`, and `f` is one of the
program's functions, with scalar parameters and no origin. -/
structure ScalarCallee (prog : Program) (f : Name) (fd : FunDecl) : Prop where
  free : structFree prog f = true
  found : findCallee prog f = some fd
  mem : fd ∈ prog.funs
  params : ∀ prm ∈ fd.params, scalarParam prm = true ∨ structParam prog prm = true
  origin : fd.origin = none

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

/-- A call that runs no code of a struct names no method of a struct. -/
theorem methodStruct_free {prog : Program} {f s m : Name} {r : Bool} (free : structFree prog f = true)
    (h : calleeMethod f = some (s, m, r)) : findStruct prog s = .none := by
  have := (Bool.and_eq_true_iff.mp free).2
  simpa [h] using this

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
