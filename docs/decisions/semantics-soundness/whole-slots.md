# Whole slots

The checker proofs for whole slots cover both body passes. After any
accepted initialized declaration, immediately destroying the root succeeds
and records exactly one move. Filling a declared hidden cell and destroying
it also succeeds. Conditional destruction handles an already empty slot;
a strict destruction of the same slot fails on a reachable flow path. For a
parameterless function whose only declaration initializes a managed local
from a nullary call, the actual function elaborator inserts a strict drop
and the body checker accepts its result in the same declaration environment.
