# Body cores: folded conditions and strict indices

A body check is its signature check, its origin check and one core
(`bodyCore`, `checkBody_core`) from a start state that records the phase,
the strict-index flag and the folding flag (`PassBodyPreservation.initial`,
which reads only the parameters). The type and flow passes run it behind
the convention and shape checks of `checkFun`, `checkInit` and
`checkMethod`, with an owner for free functions and methods. The
folded-condition pass (`checkFolded`) runs the bare body check with `folds`
set and no owner. The strict index pass reruns the type and flow passes with
`strictIndices` set (#38, step 7).

On every lowered body the signature check is the same on the two programs
(`signature_lowered`), and so is the start state, since `initial` reads only
the parameters, which lowering keeps (`SameSig`). The origin check is the same given
the same answer about resolution (`origin_lowered`), and it keeps accepting
when that answer is true less often (`origin_weaker`). So a body check
carries its acceptance whenever its core does (`CoreKeeps`, `body_keeps`),
and its missing return too when the core keeps it (`exact`).

`checkElaborated_of_cores` reduces the recheck of an accepted source to
these obligations, each about that one source, so their proofs may use its
acceptance:

- `Keeps true s.core strict .type false`, which also keeps the missing return,
  and `Keeps false s.core strict .flow false`, in each index mode the source
  selects (`strict := true` only when `indexedCalls` holds);
- `Keeps false s.core false .type true` when the source folds;
- `ResolutionKept`: resolution before an origin that accepts on the explicit
  program accepts on the source. The type and flow passes check bodies with
  an owner, so `checkOrigin` reads `resolvesBefore`, and `resolvedBefore`
  collects the names in bodies (`stmtsNames`). Elaboration adds names (the
  hidden temporaries and their types) and removes none, so the explicit
  closure covers at least as many declarations and accepts less often. No
  difference was found in 29,770 resolutions over the corpus. The folded
  pass has no owner and needs none of this.

Instantiation needs nothing (`checkInstBodies_elaborateSource`). The
statement induction planned for #38, stopped by the ruling of 2026-12-07
(ADR-2026-12-07-0953), would have had to hold for every value of `folds` and
`strictIndices`. `folds` is read only by `rejectFolded`, which changes no
state. Its sites:

- `checkCond` rejects a condition of the form `.unary .truth _`, the test
  that inference inserts for an `Int` or a list.
- `checkedBinaryTy` rejects `and` and `or` when an operand has that form, or
  when both operands have the same `Int` or list type.
- `not` in `checkExprAs` rejects an operand of `Int` or list type.

Elaboration only wraps operands (`stripExpr_elabExpr`, `stripExpr_tempExpr`),
so an explicit operand has the `truth` form only where its source does. The
syntactic tests can therefore skip a rejection that the source makes, never
add one. The type tests agree once the operand types are preserved.

Searches found no counterexample. Every program in `tests/` was checked with
five variants that hold constant tests: a dead loop first in `main`, a dead
copy of each simple statement in a `while False` or an `if False`, each
simple statement under `if True`, and `and True` or `False or` around each
condition. Of the 26,310 programs these give, 2,604 were accepted, 1,646 of
them folding. Generator seeds 5000–6499 and their equivalent variants, 10,558
programs, give 63,348 programs in the same way. Of these, 54,115 were
accepted, 49,149 of them folding. No accepted program failed the recheck. No
body accepted by the source's folded or strict check failed the explicit
one. The generator writes no call in an index. So each corpus program was
also checked with every index rewritten as a call of an appended identity
function on `Int`, with and without a dead loop first in `main`. Of the
8,770 programs this gives, 1,122 were accepted. 370 of those call in an
index, and 188 of the 370 also fold. None failed the recheck, and no body
accepted by the source's strict or folded check failed the explicit one.
