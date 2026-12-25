# Accepted programs recheck after elaboration by test

Status: accepted
Tier: direction; area: semantics

## Decision

That the checker accepts the elaboration of every source program it
accepts, `checkSource p = .ok ir → checkElaborated ir = .ok ()`, is a
tested property, not a theorem. Every build checks it on each accepted
source program under `tests/` (`MojoGrimoireSuite`) and on the generated
programs of `MojoGrimoireSuite.Generated` and `MojoGrimoireTest.Gen.Scalar`.
Gate G2 is the soundness theorem for the whole language with a clean axiom
audit; of the roadmap's elaboration theorem, its first half stays proved
(`stripProgram_elaborateSource`) and its second half is this test. The
results already merged under #38 stay, and so do its checker fixes. The
human ruled on 2026-12-07.

## Why

No soundness theorem uses it: soundness runs the elaboration from the
source checker's verdict. The theorem is about the executable checker,
which copies the compiler's verdicts and the order of its errors, so a
proof replays that checker on the rewritten program, and every change to
the checker's order of errors becomes proof work. Every counterexample found so far came from
searching the corpus and generated programs, which the test keeps doing.
Soundness for structs and destruction proves what it needs about inserted
drops as part of its own invariant.

## Rejected alternatives

Finishing the proof as planned was rejected by the human's ruling of
2026-12-07, for the reasons above. A separate typing relation for
elaborated programs would give smaller proofs but redesign Phase 2; it is
reconsidered if the struct soundness proofs grow as #38 did.
