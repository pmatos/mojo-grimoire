# An index of an Int other than 0 (D-0009, provisional)

```
def main():
    var k = 7
    print(k[1])
```

The compiler ignores the index of an `Int`, and prints `7`. The
specification checks it as the index of an array of length 1: a constant
index out of range is `constantIndexOutOfBounds`, and a computed one stops
the run with `indexOutOfBounds`.
