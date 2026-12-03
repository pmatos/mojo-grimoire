# Current decisions about soundness

The agreed Phase 2 theorem concerns the actual checker and interpreter.
For every accepted program in the stated fragment and every amount of
fuel, running its elaboration at the default depth must finish or report
fuel exhaustion or an out-of-bounds index. An ownership or type error
gives `stuck` and is forbidden. The statement also applies to the checked
driver by unfolding its successful-check branch (ADR-2026-12-03-1316).

The human agreed the sequence in epic #30 on November 16, 2026. The first
fragment (#32) has a single scalar `main`. Later issues widen the syntax
through calls, structs, destruction, lists and references. The full
soundness theorem and preservation of acceptance by elaboration together
form gate G2. A theorem about a separate evaluator was rejected because it
would require a proof connecting that evaluator to the executable.

The first part of #32 defines the scalar grammar and proves the empty
main case of the statement. In a frame that agrees with the checker, the
evaluator reads a live initialized scalar variable at its checked type or
exhausts its fuel or depth budget. A branch join can mark a variable as
possibly uninitialized even when the branch actually taken assigned it.
The frame relation distinguishes such a slot from one that must be blank.
The continuation's live parts matter because elaboration destroys an
owned value after its last use. The proofs of expression evaluation,
statement and block preservation, and soundness for all scalar programs
continue in #32.
