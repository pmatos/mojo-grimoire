# An index before an unknown field

```
def main():
    var xs = [1]
    xs[missing].bad[0] = 9
```

The compiler reports `unknownVariable` for `missing`, the first error
in the assignment target. The specification reports `unknownAttribute`
for `bad`. The same difference occurs with a list or a range in place
of the array, and with `+=` in place of `=`
([#1479](https://github.com/pmatos/mojo-grimoire/issues/1479)).
