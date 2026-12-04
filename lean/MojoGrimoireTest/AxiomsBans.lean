import MojoGrimoireTest.AxiomsGuard

/-!
Guard tests for two bans of the axiom check (ADR-2026-11-15-1906, #544): a
declaration with an `init` attribute, and a proof by native evaluation. Each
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
