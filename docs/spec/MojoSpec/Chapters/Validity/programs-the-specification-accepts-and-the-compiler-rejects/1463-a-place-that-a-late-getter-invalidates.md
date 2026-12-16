## A place that a late getter invalidates

```
def main():
    var m = M()         # M declares __getitem__ and __setitem__
    var xs: List[Int] = [1, 2, 3]
    two(m[xs], xs[0])   # the getter appends to its mut argument
```

The compiler locates `xs[0]` before it calls the getter, and rejects the
program, because the getter invalidates `xs[0]`. The specification accepts
it. The same holds for the arguments of a struct's method, `print` and
`range`, for the operands of an operator, and for two elements of one
literal, as in `xs.extend([m[xs], xs[0]])`. Two arguments of a list's method
are checked as the compiler does
([#1463](https://github.com/pmatos/mojo-grimoire/issues/1463)).
