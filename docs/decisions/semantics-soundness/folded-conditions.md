# Folded conditions and indexed calls

Since 2026-12-24 the checker has no pass for programs that fold (#346):
`checkFolded`, `programFolds`, `rejectFolded` and `State.folds` are gone, and
what this page says of them describes the proofs written before.

The whole-program diagnostic deciding whether to check folded conditions is
preserved for every program (`programFolds_elabProgram`), including full-precision
integers that differ from their fixed-width runtime values. The test that
schedules the stricter index check is also preserved (`indexedCalls_elabProgram`).
