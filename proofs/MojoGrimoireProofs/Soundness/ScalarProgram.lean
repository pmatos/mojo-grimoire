import MojoGrimoireProofs.Check.EnvCases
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
  ordinary : OrdinaryCallee f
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

/-- A call that runs no code of a struct constructs none. -/
theorem calleeStruct_free {prog : Program} {f : Name} (free : structFree prog f = true) :
    calleeStruct prog f = .none := by
  simpa [structFree] using (Bool.and_eq_true_iff.mp free).1

/-- An ordinary callee that runs no code of a struct names no struct. -/
theorem findStruct_free {prog : Program} {f : Name} (ordinary : OrdinaryCallee f) (free : structFree prog f = true) :
    findStruct prog f = .none :=
  (ordinary.struct prog).symm.trans (calleeStruct_free free)

/-- A call that runs no code of a struct names no method of a struct. -/
theorem methodStruct_free {prog : Program} {f s m : Name} {r : Bool} (free : structFree prog f = true)
    (h : calleeMethod f = some (s, m, r)) : findStruct prog s = .none := by
  have := (Bool.and_eq_true_iff.mp free).2
  simpa [h] using this

/-- An ordinary name finds a function of the program under that name. -/
theorem findFun_mem {prog : Program} {f : Name} (ordinary : OrdinaryCallee f) {fd : FunDecl}
    (found : findFun prog f = some fd) : fd ∈ prog.funs := by
  simp only [findFun, ordinary.turns, Bool.not_false, ite_true, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_none] at found
  exact List.mem_of_find?_eq_some found

/-- The callee of an ordinary call that runs no code of a struct is one of
the program's functions. -/
theorem findCallee_mem {prog : Program} {f : Name} (ordinary : OrdinaryCallee f) (free : structFree prog f = true)
    {fd : FunDecl} (found : findCallee prog f = some fd) : fd ∈ prog.funs := by
  unfold findCallee at found
  cases hf : findFun prog f with
  | some g =>
    rw [hf] at found
    cases found
    exact findFun_mem ordinary hf
  | none =>
    rw [hf] at found
    split at found
    · simp_all
    · rename_i h
      simp [methodStruct_free free h] at found
    · simp at found

/-- Given the function that an ordinary call runs, its signature is
determined. -/
theorem callSig_of_found {prog : Program} {f : Name} {fd : FunDecl} (ordinary : OrdinaryCallee f)
    (free : structFree prog f = true) (found : findCallee prog f = some fd) :
    callSig prog f = .ok (funSig fd false) := by
  simp only [callSig, ordinary.stringSig, ordinary.inPlace, ordinary.exponent,
    show (Option.none <|> Option.none : Option Signature) = Option.none from rfl, ordinary.library, ordinary.tuple, ordinary.address, ordinary.none,
    ordinary.vector, ordinary.isNone, ordinary.isNotNone, ordinary.bound, ordinary.method, ordinary.met,
    ordinary.set, ordinary.within, ordinary.chain, ordinary.falls, ordinary.lacks, ordinary.fault, Option.isSome_none, Bool.or_false,
    calleeStruct_free free, found, ordinary.noMethod, Bool.false_eq_true, ite_false]
  rfl

/-- An ordinary call that runs no function has no signature. -/
theorem callSig_missing {prog : Program} {f : Name} (ordinary : OrdinaryCallee f)
    (free : structFree prog f = true) (fits : findCallee prog f = none → unfitSig f = none)
    (missing : findCallee prog f = none) : ∃ err, callSig prog f = .error err := by
  simp only [callSig, ordinary.stringSig, ordinary.inPlace, ordinary.exponent,
    show (Option.none <|> Option.none : Option Signature) = Option.none from rfl, ordinary.library, ordinary.tuple, ordinary.address, ordinary.none,
    ordinary.vector, ordinary.isNone, ordinary.isNotNone, ordinary.bound, ordinary.method, ordinary.met,
    ordinary.set, ordinary.within, ordinary.chain, ordinary.falls, ordinary.lacks, ordinary.fault, Option.isSome_none, Bool.or_false,
    calleeStruct_free free, missing, fits missing, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals exact ⟨_, rfl⟩

/-- An ordinary call that runs no code of a struct has the signature of
the function it runs. -/
theorem callSig_ok {prog : Program} {f : Name} (ordinary : OrdinaryCallee f) (free : structFree prog f = true)
    (fits : findCallee prog f = none → unfitSig f = none) {sig : Signature} (ok : callSig prog f = .ok sig) :
    ∃ fd, findCallee prog f = some fd ∧ sig = funSig fd false := by
  cases hc : findCallee prog f with
  | some fd =>
    rw [callSig_of_found ordinary free hc] at ok
    cases ok
    exact ⟨fd, rfl, rfl⟩
  | none =>
    obtain ⟨err, missing⟩ := callSig_missing ordinary free fits hc
    cases missing.symm.trans ok

/-- An ordinary call that runs no code of a struct and whose signature is
not found runs no function of the program. -/
theorem callSig_error {prog : Program} {f : Name} (ordinary : OrdinaryCallee f) (free : structFree prog f = true)
    {err : CheckError} (h : callSig prog f = .error err) : findCallee prog f = none := by
  cases hc : findCallee prog f with
  | none => rfl
  | some fd => cases (callSig_of_found ordinary free hc).symm.trans h

/-- A call that runs no code of a struct reads no getter late. -/
theorem lateGetter_free {prog : Program} {f : Name} (free : structFree prog f = true) :
    lateGetter prog f = false := by
  have none : pairedMethod prog setterFor f = .none := by
    unfold pairedMethod
    cases h : pairedCallee setterFor f with
    | none => rfl
    | some c =>
      obtain ⟨s, m, o⟩ := c
      have missing : findStruct prog s = .none := by
        simp only [pairedCallee, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨-, -, ⟨s', m', r⟩, callee, h⟩ := h
        cases r <;> cases named : setterFor (baseName m') <;> simp [named, guard] at h
        obtain ⟨rfl, -, -⟩ := h
        exact methodStruct_free free callee
      simp [missing]
  rw [lateGetter, none]
  rfl

/-- In a program of the fragment, a call that runs no code of a struct
runs one of its functions, with scalar parameters and no origin. -/
theorem OpFunctions.callee {prog : Program} (fragment : OpFunctions prog) {f : Name}
    (ordinary : OrdinaryCallee f) (free : structFree prog f = true) {fd : FunDecl} (found : findCallee prog f = some fd) :
    ScalarCallee prog f fd := by
  have mem := findCallee_mem ordinary free found
  obtain ⟨params, -, origin, -⟩ := opFun_parts (fragment.2.1 fd mem)
  exact ⟨ordinary, free, found, mem, params, origin⟩

/-- In a program of the fragment, the signature of a call that runs no
code of a struct is that of the function it runs, which returns no
reference. -/
theorem OpFunctions.signature {prog : Program} (fragment : OpFunctions prog) {f : Name}
    (ordinary : OrdinaryCallee f) (free : structFree prog f = true)
    (fits : findCallee prog f = none → unfitSig f = none) {sig : Signature} (ok : callSig prog f = .ok sig) :
    ∃ fd, ScalarCallee prog f fd ∧ sig = funSig fd false := by
  obtain ⟨fd, found, rfl⟩ := callSig_ok ordinary free fits ok
  exact ⟨fd, fragment.callee ordinary free found, rfl⟩

/-- In a program of the fragment, a function's result is `None`, an
`Int` or a `Bool`. -/
theorem OpFunctions.result {prog : Program} (fragment : OpFunctions prog) {fd : FunDecl}
    (mem : fd ∈ prog.funs) : fd.result = .noneType ∨ fd.result = .int ∨ fd.result = .bool :=
  (opFun_parts (fragment.2.1 fd mem)).2.2.2.1

/-- The function that an ordinary call runs has the name that the call gives, so
it gathers no arguments, is not what `T(copy=x)` stands for and makes no constant. -/
theorem ScalarCallee.gather {prog : Program} {f : Name} {fd : FunDecl} (callee : ScalarCallee prog f fd) :
    isGather fd.name = false ∧ isCopyMaker fd.name = false ∧ isConstantMaker fd.name = false := by
  have found := callee.found
  unfold findCallee at found
  rw [callee.ordinary.noMethod] at found
  split at found
  · next g function =>
    cases found
    simp only [findFun, callee.ordinary.turns, Bool.not_false, ite_true, Option.orElse_eq_orElse, Option.orElse_eq_or,
      Option.or_none] at function
    have named : fd.name = f := by simpa using List.find?_some function
    rw [named]
    exact ⟨callee.ordinary.gather, callee.ordinary.maker, callee.ordinary.constant⟩
  · contradiction
  · cases found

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
