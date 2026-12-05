# Folded conditions and indexed calls

The whole-program diagnostic deciding whether to check folded conditions is
preserved for every program (`programFolds_elabProgram`), including full-precision
integers that differ from their fixed-width runtime values. The test that
schedules the stricter index check is also preserved (`indexedCalls_elabProgram`).
