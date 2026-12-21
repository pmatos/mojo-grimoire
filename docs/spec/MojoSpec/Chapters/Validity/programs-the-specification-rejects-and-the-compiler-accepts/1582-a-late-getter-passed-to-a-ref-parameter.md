## A late getter passed to a `ref` parameter

```
def main():
    var m = M()         # M declares __getitem__ and __setitem__
    var xs: List[Int] = [3]
    rf(m[xs], 1)        # a late getter passed to a ref parameter
```

The compiler calls the getter and passes its result to `rf`, which takes
its first argument `ref`, and runs the program. The specification
rejects it as an implicit copy. Beside an element of the list that the
getter changes, as in `rf(m[xs], xs[0])` or `rf3(xs[0], m[xs])`, where
`rf3` takes `xs[0]` as a `var`, the compiler reports an invalidated
reference
([#1582](https://github.com/pmatos/mojo-grimoire/issues/1582)).
