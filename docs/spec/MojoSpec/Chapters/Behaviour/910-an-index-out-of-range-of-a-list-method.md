# An index or a length out of range of a list method

```
def main():
    var xs: List[Int] = [1, 2, 3]
    xs.swap_elements(0, 5)
    print(xs[0])
```

The compiler's default build checks neither the indices of
`swap_elements`, `unsafe_get` and `unsafe_set` nor the length that
`shrink` and `resize` take, except `shrink`'s beyond the length: out of
range they read and write past the list, or leave a negative length. The
specification fails at run time there, as the compiler's checked build
(`-D ASSERT=all`) does
([#910](https://github.com/pmatos/mojo-grimoire/issues/910)). A call of
`unsafe_get` with a constant index below zero, always out of range, gives
a copy of the element where the compiler gives a reference, which a `ref`
bound to it or a `mut` argument shows
([#998](https://github.com/pmatos/mojo-grimoire/issues/998)).
