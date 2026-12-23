# A comparison of elements without equality

```
@fieldwise_init
struct P(Copyable):
    var n: Int

def main():
    var xs: List[P] = [P(1)]
    var ys: List[P] = [P(1)]
    print(xs == ys)
```

The compiler reports the violated constraint of `==`, that the elements
conform to `Equatable`: `violatedConstraint`. The specification reports
`implicitCopy`, and `typeMismatch` when one side is an empty literal, as in
`xs == []`. Two arrays of such elements give `implicitCopy` too
([#1596](https://github.com/pmatos/mojo-grimoire/issues/1596)).
