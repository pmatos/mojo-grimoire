# Destruction at function entry

The complete destruction preamble of an ordinary function also passes
the type and flow checkers in their real initial parameter state for any
body with distinct parameter names. In particular, `checkBlock` accepts the entire
elaborated empty body for every accepted signature, including
all inserted destructions of unused owned arguments
(`entry_accepts`, `elabFun_empty_accepts`, #38). For a method with a
`deinit` parameter, whose fields die field by field (#842), the preamble
is proved only for the empty body (`entry_run`); #919 extends
`entry_accepts` to it.
