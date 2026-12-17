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

- `find_call`, `strip_call`, `replace_call`, `join_call`, `count_call`,
  `repeat`, `repeat_method` and `find_bound`: the compiler runs or
  classes them. They are outside the subset (exit 3) by the human's
  ruling of 2026-12-17 on #243, until each member is modelled.
- `eq_bound`: the compiler reports a reference to an overloaded
  declaration, which has no class. The model gives
  `unsupportedBoundMethod`.
- `ne_bound_print` and `lacked_member` agree.
