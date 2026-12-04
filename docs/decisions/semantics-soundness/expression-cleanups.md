# Cleanups in expressions

The explicit checker validates ordinary expression cleanups as well as
hidden cells. A short-circuit expression joins the lifetime of a slot
whose destruction depends on taking the right operand. A getter that
Mojo loads late retains its receiver and releases its slots at load, in
the order the consuming operation reads its operands. Borrowed arguments
must remain available after pre-call destruction.

Ordinary calls copy `var` arguments before they load deferred getters. A
borrowed one-element integer literal retains its operand until that load,
including the fill of any temporary cell named for it.
