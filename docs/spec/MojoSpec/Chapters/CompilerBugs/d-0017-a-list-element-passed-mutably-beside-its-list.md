# A list element passed mutably beside its list (D-0017, provisional)

```
def bump(mut w: W, xs: List[W]):    # W has a field n: Int
    w.n += 10
    print(xs[0].n)

def main():
    var xs: List[W] = [W(1), W(2)]
    bump(xs[0], xs)
    print(xs[0].n)
```

The compiler accepts the call. At its default level the callee's read of
the list misses the write it has just made through the element, and it
prints `1` and `11`; at `-O0` it prints `11` and `11`. The same holds for
an element passed through a `ref` whose origin is mutable. The
specification rejects the call as `argumentExclusivity`, as the compiler
does an element of an array beside its array. It does not yet read origin
parameters, and will reject the `ref` form once it does
([#557](https://github.com/pmatos/mojo-grimoire/issues/557)). An element
passed to a `ref` that cannot be written through stays valid beside its
list.
