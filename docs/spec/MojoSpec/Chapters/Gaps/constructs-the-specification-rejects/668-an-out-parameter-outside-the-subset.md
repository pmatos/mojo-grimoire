## An `out` parameter outside the subset

```
def one(out self: Int):
    self = 1

def main():
    print(one())
```

An `out` parameter of a free function is the call's result. Two shapes of
it remain outside the specification. One that is named `self` is outside the
subset: the compiler accepts this program and prints `1`, and reports
`uninitializedUse` when the function leaves the result unset. When a generic
function leaves its result unset, as `def pick[T: Copyable](x: T, out r: T): pass`
does, the specification reports `uninitializedUse`, where the compiler reports
`uninitializedAtExit`
([#668](https://github.com/pmatos/mojo-grimoire/issues/668)).
