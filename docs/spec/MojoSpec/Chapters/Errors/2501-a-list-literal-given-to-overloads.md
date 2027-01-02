# A list literal given to overloads

```
def f(x: ImmSpan[UInt8, _]) -> Int:
    return len(x)


def f(s: StringSpan) -> Int:
    return 0


def main():
    print(f([1.5]))
```

Both reject the call. A list literal of numbers fits the first function until the call is instantiated, where the
compiler finds that `1.5` is no `UInt8`: `violatedConstraint`. The specification says so for a function of
one form, but with several it finds that none fits: `noMatchingInit`. For `f([])` the compiler reports
`noMatchingInit`, and the specification `typeMismatch`
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
