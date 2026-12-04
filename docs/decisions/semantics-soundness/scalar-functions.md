# Programs of scalar functions

Theorem `soundScalarFunctions` proves `SoundOnSource ScalarFunctions`,
the first step of #33. The fragment has no structs and any number of
functions, under any names and in any declaration order, each taking no
parameters, returning `None`, with no origin and a body in the scalar
grammar of [the scalar fragment](scalar-main.md). Acceptance requires one
of them to be `main`. The scalar grammar has no calls yet, so the other
functions are checked but never run. `runScalarFunctions` allows every
interpreter stack depth as well as every amount of fuel, and
`soundScalarMain` now follows from it (`ScalarMain.functions`).

Acceptance runs the flow check of every declared function, whatever the
recorded declaration order, and declares the `main` that a run looks up
(`accepted_fun_block`, `accepted_main`). Each body is checked from the
frame of its parameters (`funStart`), in the ordinary pass that
acceptance always runs. The single-main checking lemmas of #32 gave way
to these. Elaborating a parameterless function
with a scalar source body changes nothing, whatever its name: its source
declarations own no slot that needs a drop (`elabFun_scalar`,
`elabProgram_scalar_source`). A run looks up `main`, and calls it with no arguments
(`runMain_of_block`).

Calls, parameters by convention, `return`, argument exclusivity and
operand order remain in #33.
