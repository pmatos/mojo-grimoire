import MojoGrimoireTest.AxiomsGuard
import Std.Tactic.BVDecide.Bitblast.EfficientEval

/-!
Guard tests for the bans of the axiom check that the human ruled on
2026-12-04 (ADR-2026-11-15-1906, #544): an `init` attribute, native
evaluation, a hand-written `_unsafe_rec` and the state primitives. Each
case declares what it needs in a scratch environment, asks `untrusted`
about each declaration, and throws the environment away, as
`MojoGrimoireTest.AxiomsGuard` does.

With `init`, the compiled value of `flag` is the result of `mkTrue`, while
the kernel unfolds `flag` to `false`; a proof by native evaluation of
`flag = true` would then hold beside `rfl : flag = false`.
-/

open Lean MojoGrimoireTest.AxiomsGuard

/--
info: mkTrue: trusted
flag: has an init attribute
atLoad: has an init attribute
-/
#guard_msgs in
run_cmd
  verdicts
    (elabSource ["def mkTrue : IO Bool := pure true",
      "@[init mkTrue] def flag : Bool := false",
      "@[init] def atLoad : IO Unit := pure ()"])
    [`mkTrue, `flag, `atLoad]

/--
info: twoNative: depends on the axioms [twoNative._native.native_decide.ax_1_1]
twoKernel: trusted
-/
#guard_msgs in
run_cmd
  verdicts
    (elabSource ["theorem twoNative : 1 + 1 = 2 := by native_decide",
      "theorem twoKernel : 1 + 1 = 2 := by decide"])
    [`twoNative, `twoKernel]

/--
info: myFlag: has an init attribute
myBuiltin: has an init attribute
twoNativeDecide: depends on the axioms [twoNativeDecide._native.decide.ax_1_1]
-/
#guard_msgs in
run_cmd
  verdicts
    (elabSource ["initialize myFlag : Bool ← pure true",
      "builtin_initialize myBuiltin : Bool ← pure true",
      "theorem twoNativeDecide : 1 + 1 = 2 := by decide +native"])
    [`myFlag, `myBuiltin, `twoNativeDecide]

/-!
A hand-written `odd._unsafe_rec` becomes the compiled code of `odd`, so
`odd 3` would run as `true` while the kernel proves it `false`. Lean's own
`_unsafe_rec` for well-founded recursion is `partial` and passes.
-/

/--
info: odd._unsafe_rec: is an _unsafe_rec that Lean did not make
odd: trusted
halve._unsafe_rec: trusted
halve: trusted
-/
#guard_msgs in
run_cmd
  verdicts
    (elabSource ["def odd._unsafe_rec (n : Nat) : Bool := n == n",
      "def odd (n : Nat) : Bool := n == n + 1",
      "def halve (n : Nat) : Nat := if h : n = 0 then 0 else halve (n / 2) + 1\n\
        termination_by n\ndecreasing_by omega"])
    [`odd._unsafe_rec, `odd, `halve._unsafe_rec, `halve]

/--
info: viaRunST: uses [runST]
viaToken: uses [Void.mk, Void]
viaPrim: uses [ST.Prim.Ref.get]
-/
#guard_msgs in
run_cmd
  verdicts
    (elabSource ["def viaRunST : Nat := runST fun _ => pure 1",
      "def viaToken : Void Unit := Void.mk ()",
      "def viaPrim (r : ST.Ref Unit Nat) : ST Unit Nat := ST.Prim.Ref.get r"])
    [`viaRunST, `viaToken, `viaPrim]

/-!
IO code that passes the world token by hand can use it twice; it must name
the token's type, under either name, or the result that carries it. Plain
`do` code names none of them. A theorem that unfolds `ST` is rejected too,
since `Classical.choose` could draw the token's type out of its proof.
-/

/--
info: reuseIO: uses [ST.Out.mk, Void, ST.Out]
viaVal: uses [ST.Out.val, Void.nonemptyType]
okIO: trusted
unfoldsST: uses [ST.Out.mk, ST.Out.val, Void, ST.Out, ST.Out.state]
-/
#guard_msgs in
run_cmd
  verdicts
    (elabSource ["def reuseIO : BaseIO (Nat × Nat) := fun w =>\n\
        match IO.monoNanosNow w with\n\
        | ⟨a, _⟩ => match IO.monoNanosNow w with | ⟨b, w'⟩ => ⟨(a, b), w'⟩",
      "def viaVal (r : IO.Ref Nat) (w : (Void.nonemptyType IO.RealWorld).type) : Nat :=\n\
        ((r.get : BaseIO Nat) w).val",
      "def okIO : IO Nat := do let r ← IO.mkRef 1; r.set 2; r.get",
      "theorem unfoldsST (x : ST Unit Nat) : (x >>= pure) = x := by\n\
        funext s; simp only [bind, ST.bind, pure, ST.pure]"])
    [`reuseIO, `viaVal, `okIO, `unfoldsST]

/-!
`EvalM.run` of `Std` is private, reached only with `import all`, and hands
its caller's code to `runST`, so it counts. The private matcher of
`List.anyM`, which Lean's own lemmas use, does not.
-/

/-- info: true false -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let named (suffix : Name) := env.constants.map₁.toList.find? fun (n, _) =>
    isPrivateName n && suffix.isSuffixOf n
  let check (suffix : Name) :=
    (named suffix).any fun (n, _) => MojoGrimoireTest.privateEscape env n
  logInfo m!"{check `EfficientEval.EvalM.run} {check `List.anyM.match_1}"
