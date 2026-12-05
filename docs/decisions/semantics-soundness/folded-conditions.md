# Folded conditions and indexed calls

The whole-program diagnostic deciding whether to check folded conditions is
preserved for every program (`programFolds_elabProgram`), including full-precision
integers that differ from their fixed-width runtime values. The test that
schedules the stricter index check is also preserved (`indexedCalls_elabProgram`).

The body checks these tests enable need nothing of their own (#38, step 7).
The folded pass and the strict index pass run the same body check as the
ordinary type and flow passes; only the start state's `folds` and
`strictIndices` flags differ. A body check is its signature check, its
origin check and then one core (`bodyCore`, `checkBody_core`). For every
lowered body the signature, the start state and the origin check are the
same on the two programs, given the same answer about resolution before an
origin (`signature_lowered`, `initial_lowered`, `origin_lowered`). So a
body check carries its acceptance and missing return whenever its core does
(`CoreKeeps`, `body_keeps`). `checkElaborated_of_cores` reduces the recheck
of an accepted source to one obligation per body core: the type and flow
cores in each index mode the source selects, and the type core with `folds`
set when the source folds. Instantiation needs nothing
(`checkInstBodies_elaborateSource`).

The folded pass calls the body check without an owner, so it never asks
whether declarations resolve before an origin (`folded_of_cores`). The type
and flow passes do. Their lift needs `ResolutionKept`: resolution that
accepts on the explicit program accepts on the source. Elaboration adds
names to a body's text, those of the hidden temporaries and their types,
and removes none, so the explicit resolution covers at least as many
declarations and accepts less often. No difference was found in 29,770
resolutions over the corpus. The proof over the resolution loop remains in
#38.

`folds` is read only by `rejectFolded`, which changes no state, so the
statement induction of #38 must hold for every `folds` and `strictIndices`
value. Two of the three `rejectFolded` sites, `checkCond` and
`checkedBinaryTy`, test whether an operand is the inserted `truth` test of
an `Int` or a list. Elaboration only wraps operands (`stripExpr_elabExpr`,
`stripExpr_tempExpr`), so an explicit operand is such a test only where its
source is: at those sites the explicit check can skip a rejection that the
source makes, never add one. The third site, `not` of an `Int` or a list,
reads only the operator and the operand's type.

Searches found no counterexample. Every program in `tests/` was checked with
five variants that hold constant tests: a dead loop first in `main`, a dead
copy of each simple statement in a `while False` or an `if False`, each
simple statement under `if True`, and `and True` or `False or` around each
condition. Of 26,310 programs, 2,604 were accepted, 1,646 of them folding.
None failed the recheck. No body accepted by the source folded or strict
check failed the explicit one. Generator seeds 5000–6499 and their
equivalent variants, 10,558 programs, were checked with the same five
variants: 54,115 accepted, 49,149 of them folding, and none failed. The
generator writes no call in an index, so the strict tier was exercised only
by the 84 accepted corpus programs that hold one.
