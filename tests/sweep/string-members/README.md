# Feature: the members of a stored String

A feature of the rule loop, opened by the review of the storage part of
#238 ([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
Each probe here is a disagreement that the model still has.

## Hypothesis

A first guess, to be tested by the probes, not yet confirmed:

A String has the members that the pin's standard library declares. A
call of one runs it. A member named without a call is a closure, which
gives `unsupportedBoundMethod`, except an overloaded one, whose message
has no class yet. Only a name that String lacks gives `unknownAttribute`.

## Probes

- `find_call`, `strip_call`, `replace_call`, `join_call`, `count_call`
  and `repeat_method`: the compiler runs them. The model gives
  `unknownAttribute`, since it has no operation for them.
- `repeat`: `s * 2` runs on the compiler. The model gives
  `typeMismatch`.
- `find_bound`: a method that the model lacks, named without a call.
  The compiler gives `unsupportedBoundMethod` and the model
  `unknownAttribute`.
- `eq_bound`: the compiler reports a reference to an overloaded
  declaration, which has no class. The model gives
  `unsupportedBoundMethod`.
- `ne_bound_print` and `lacked_member` agree.

Whether the members the model lacks are modelled, or put outside the
subset until they are, waits for the human's ruling on #243.
