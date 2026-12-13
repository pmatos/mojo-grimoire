# Printing `Self` in a method

```
struct T(Movable):
    var x: Int

    def m(self):
        print(Self)

def main():
    print(1)
```

In `T.m` the compiler gives `Self` the type `AnyStruct[T]` and reports
`notPrintable`, since that type does not conform to `Writable`. The
specification reports `unknownVariable`. Writing `print(T)` in the
method or in `main` gives the same disagreement
([#1166](https://github.com/pmatos/mojo-grimoire/issues/1166)).
