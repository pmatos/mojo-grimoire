## List methods that skip bounds checks

```
def main():
    var xs: List[Int] = [1, 2, 3]
    xs.swap_elements(0, 2)
    print(xs[0], xs[2])
```

The compiler's `List` has `swap_elements`, `shrink`, `resize`, `unsafe_get`
and `unsafe_set`, which do not check their indices or sizes in a default
build: out of range they print what memory holds, or leave a negative
length. The specification has none of them yet; what they do out of range
waits for a ruling
([#910](https://github.com/pmatos/mojo-grimoire/issues/910)).
