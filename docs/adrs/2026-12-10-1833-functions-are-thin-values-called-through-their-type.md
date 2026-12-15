# Functions are thin values, called through their type

Status: accepted
Tier: direction; area: semantics

## Decision

A function used as a value is `Expr.funRef f`, an rvalue of type
`Ty.fn params result raises`, whose run-time value is `Value.fn f`. A
function type is thin, `def(…) thin [raises] -> T`, passed by value and
implicitly copyable.

A call of anything but a function's name is `Expr.callValue t c args`.
Its callee `c` is its first operand, passed by value. `t` is the
callee's function type, which inference fills; every later phase passes
the arguments as `t` says. Any value of a
function type converts to a type that differs only in the names of its
own parameters (`fnConverts`). A place bound to a `mut` or `ref`
parameter may also differ in the names of nested function types
(`expectBound`). A function's name also converts to a type that turns
`read` into `mut` or `var`, or a function that does not raise into a
raising type (`nameConverts`).

`FunDecl` gains `raises`, so that a function's type says whether it
raises.

## Why

The compiler gives `var g = inc` the type `def inc(x: Int) thin -> Int`,
passes it in registers and warns that `g^` has no effect. A call through
a converted type passes its arguments as the type says: a `read`
parameter seen as `var` gets an owned argument, which the call destroys
after the callee returns. So the call must carry the type it was checked
against, not the callee's declaration. The callee's expression is
evaluated first (`pick()(arg())` prints `pick` first), but a callee place
is read after the arguments, as any by-value operand is. The compiler
converts conventions or `raises` only for a function's name.

## Rejected alternatives

- A call of a value that looks up the callee's declaration at run time.
  It would pass a `var` argument by reference after a conversion, and
  never destroy it where the compiler does.
- Closures and non-thin types in the same change. They need captures and
  a trait, which the subset does not have. They stay syntax errors, and #937
  tracks them.
- Keeping `raises` out of `FunDecl`. A function type would then never say
  that it raises, and the model would accept assigning a raising function
  to a type that does not raise, which the compiler rejects.
