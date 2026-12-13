# A `copy` called on a struct's name

```
struct S(Copyable):
    pass


def main():
    var a = S.copy()
```

The compiler reports `S.copy()`, with no receiver, as `arityMismatch`.
The specification reports `unknownVariable`. It also rejects `S.copy(s)`
and the other uses, on a struct's name, of a member that the struct does
not declare, which the compiler accepts
([#1249](https://github.com/pmatos/mojo-grimoire/issues/1249)).
