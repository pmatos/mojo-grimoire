# Accepted calls

On a reachable flow path the accepted source call itself establishes
whole initialization for every directly named non-alias input. Its
ordinary pass checks, deferred reads and reference-result requirements
prove this across all accepted parameter conventions. A `mut` or `ref`
argument can change which older references are valid. The call
preserves the variable records, phase and reachability across that
change. Consequently, when the caller's distinct whole slots agree
with the actual bindings and a method's receiver type agrees with its
declared type, the original successful call proves that the actual
lowered call succeeds and consumes its selected roots
(`CallInput.accepted_call`, `CallInput.accepted_method`, #38).
These results use the same declaration environment on both sides.
They leave general subexpressions, operations through local aliases,
in-place replacement, and bodies with branching and loops unproved: the human ruled on 2026-12-07 that the general case is tested, not proved (ADR-2026-12-07-0953).
