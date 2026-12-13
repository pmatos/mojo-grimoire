# Destruction at function entry

The destruction preamble that entry liveness selects among the slots a
function owns passes the type and flow checkers in their real initial
parameter state, for any body with distinct parameter names
(`FunctionExitPreservation.entry_accepts`, #919). Those slots are the whole
`var` and `mut` parameters and, for a method with a `deinit` parameter,
whose fields die field by field (#842), each field of it; the drops of any
selection of them pass in the order of the slots (`owned_drops`). In
particular, `checkBlock` accepts the entire elaborated empty body for every
accepted signature, including all inserted destructions of unused owned
arguments and fields (`elabFun_empty_accepts`, #38).

The preamble that `elabBody` writes may also drop an assigned part of a
parameter that the body replaces before any use (#396), a part inside a
field of a `deinit` parameter among them (#916). Those drops are not among
the slots a function owns, and `entry_accepts` does not cover them
(#1003).

For a function with an `out` result, `elabFun` applies `skipEntry` to the
ordered body. The result cell starts empty, so the entry drops omit the
result even when a parameter field dies first (#1193). The remaining
drops keep their order. The proof for the full preamble (#1003) must
account for this step as well as the assigned parts above.
