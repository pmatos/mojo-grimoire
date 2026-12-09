## References invalidated by a later operand

The compiler reads the first element of a bare literal, and the
places of a literal nested in a literal operand, only once the later
operands are evaluated, and rejects `[sel(xs[0], y), grow(xs)]` where
`grow` appends to `xs`, and `print([[v[0][0]]], v[0])`; the specification
accepts both ([#140](https://github.com/pmatos/mojo-grimoire/issues/140),
[#308](https://github.com/pmatos/mojo-grimoire/issues/308)).
