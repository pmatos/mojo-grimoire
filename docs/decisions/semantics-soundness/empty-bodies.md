# Empty and pass-only bodies

The complete native `checkFun` and `checkMethod` actions preserve every
accepted empty free function or method that reports no missing return,
including its events. No bounds or separate restrictions on the parameters,
origin or declared types are needed for that implication. The actual lowered
program can contain arbitrarily many strict parameter drops. The comparison
also covers diagnostic results on value-returning functions with ordinary
parameters, including missing returns, using `checkBody_empty_elabProgram`.
The actual source spelling with one or more `pass` statements also preserves
the entire body verdict for ordinary parameters and a value result
(`PassBodyPreservation.pass_body_eq`). Initializers and fieldwise
destructors have different receiver obligations.
