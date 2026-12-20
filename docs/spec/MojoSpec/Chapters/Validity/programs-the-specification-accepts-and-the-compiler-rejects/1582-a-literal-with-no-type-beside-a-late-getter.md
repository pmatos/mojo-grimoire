## A literal with no type beside a late getter

```
def main():
    var m = M()         # M declares __getitem__ and __setitem__
    var xs: List[Int] = [3]
    var w = [m[xs], xs[0]]   # the getter appends to its mut argument
    print(w)
```

The compiler rejects the program, because the getter invalidates `xs[0]`
before the literal reads it. The specification takes the elements of a
literal that is the value of a `var` one by one, so it locates `xs[0]`
after the getter has run, and accepts it. With the order reversed, as in
`var w = [xs[0], m[xs]]`, the compiler accepts the program and the
specification rejects it. Where the `var` has a type, as in
`var w: List[Int] = [m[xs], xs[0]]`, both accept it and both reject the
reversed order. A literal with no type passed to `List[Int]`, as in
`List[Int]([m[xs], xs[0]])`, behaves as the value of a `var` with no
type does
([#1582](https://github.com/pmatos/mojo-grimoire/issues/1582)).
