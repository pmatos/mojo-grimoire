## An `out` parameter outside the subset

```
def pick[T: Copyable](x: T, out r: T):
    r = x.copy()

def main():
    print(pick(4))
```

An `out` parameter of a free function is the call's result. Two shapes of
it remain outside the specification. The compiler infers `T` in a call of a
generic function with one, and prints `4`; the specification rejects the
call as `typeMismatch`. When such a function leaves its result unset, the
specification reports `uninitializedUse`, where the compiler reports
`uninitializedAtExit`. A free function whose `out` parameter is named `self`
is outside the subset: the compiler accepts `def f(out self: Int): self = 1`,
and reports `uninitializedUse` for one left unset
([#668](https://github.com/pmatos/mojo-grimoire/issues/668)).
