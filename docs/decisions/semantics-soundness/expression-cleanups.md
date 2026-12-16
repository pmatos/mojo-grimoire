# Cleanups in expressions

The explicit checker validates ordinary expression cleanups as well as
hidden cells. A short-circuit expression joins the lifetime of a slot
whose destruction depends on taking the right operand. A getter that
Mojo loads late retains its receiver and releases its slots at load, in
the order the consuming operation reads its operands. Borrowed arguments
must remain available after pre-call destruction.

Ordinary calls copy `var` arguments among the deferred getters, in operand
order (#1148). A borrowed one-element integer literal retains its operand until that load,
including the fill of any temporary cell named for it.

A collection literal retained as an argument or a printed operand
also retains its late getters (#762). The explicit form checks their
cleanups in element order when the enclosing operation builds the
literal. In `show([w[g.n]], bump_g(g))`, the later argument changes
`g` before the getter takes the changed index and releases `g`.
An index like `peek(g)` is evaluated in place and keeps its old value.
A wrapped literal used as a binary operand or as an element brings its
releases to the same load. Its getters run before the wrapper releases
its places.
A scalar literal also retains a late getter for `print` or an owned
argument. Borrowing it through a named cell still fills that cell at load.

The recheck follows direct transfers through nested literal loads.
In `print([b[0]], w[g.n], b^)`, the move of `b` follows the literal's
read. The checks for changed or consumed places still run before loading
the getters, so a call consuming `b^` instead of a direct transfer
still makes that read invalid.
