## An element read before a late getter changes its list

```
def main():
    var m = M()         # M declares __getitem__ and __setitem__
    var xs: List[Int] = [3]
    rf3(xs[0], m[xs])   # the getter appends to its mut argument
```

`rf3` takes its first argument as a `var` and its second `ref`. The
compiler rejects the program because the getter invalidates `xs[0]`. The
specification reads `xs[0]` before the getter runs, and prints `3 0`. In
the other order, `rf(m[xs], xs[0])`, both reject it as an invalidated
reference
([#1582](https://github.com/pmatos/mojo-grimoire/issues/1582)).
