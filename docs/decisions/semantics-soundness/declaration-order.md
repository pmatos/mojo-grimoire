# Declaration and member order

Elaboration preserves declaration and member order, including the fallback
for malformed metadata. The executable checker obtains the same signatures,
type and copy policies, recursive field graph, and complete struct
resolution verdict on either side (`DeclPreservation`, #38).
