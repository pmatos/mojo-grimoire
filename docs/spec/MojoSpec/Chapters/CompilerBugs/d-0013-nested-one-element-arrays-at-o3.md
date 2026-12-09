# Nested one-element arrays at -O3 (D-0013, provisional)

```
def main():
    var e = [[[1]]]
    var z = [[[0]]]
    print(e > z, e == z)
```

At its default level, `-O3`, the compiler prints `False False`. The
specification compares the elements, and prints `True False`, as the
compiler does at the lower levels.
