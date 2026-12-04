# Destruction at function entry

The complete destruction preamble of an ordinary function also passes
the type and flow checkers in their real initial parameter state for any
body with distinct parameter names. In particular, `checkBlock` accepts the entire
elaborated empty body for every accepted signature, including
all inserted destructions of unused owned arguments
(`entry_accepts`, `elabFun_empty_accepts`, #38).
