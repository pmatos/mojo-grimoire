## A literal with no type passed to `List`

```
def main():
    var m = M()         # M declares __getitem__ and __setitem__
    var xs: List[Int] = [3]
    var w = List[Int]([xs[0], m[xs]])   # the getter appends to its mut argument
    print(w)
```

The compiler accepts the program: the literal is an operand of the call
of `List[Int]`, so it copies `xs[0]` before the getter runs. The
specification takes the literal's elements as it does for the value of a
`var` with a type, so it reads `xs[0]` after the getter has appended to
`xs`, and rejects it as `invalidatedReference`. With the order reversed,
as in `List[Int]([m[xs], xs[0]])`, the compiler rejects the program and
the specification accepts it. The value of a `var` with no type, as in
`var w = [m[xs], xs[0]]`, is an operand in both
([#1582](https://github.com/pmatos/mojo-grimoire/issues/1582)).
