# A missing index and a wrong index type

```
@fieldwise_init
struct U(Copyable):
    var m: Int

    def __getitem__(self, a: Int, b: Int) -> Int:
        return 200


def main():
    var v = U(1)
    print(v[True])
```

The compiler reports the missing second index, `arityMismatch`.
The specification reports `typeMismatch` for the first index. A
Boolean variable in place of `True` gives the same difference.
For the explicit call `v.__getitem__(True)`, both report the
missing argument
([#1537](https://github.com/pmatos/mojo-grimoire/issues/1537)).
