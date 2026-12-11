# `unsafe_get` with a constant index below zero

```
def main():
    var xs: List[Int] = [1, 2]
    ref r = xs.unsafe_get(-1)
    print("x")
```

The compiler gives a reference to the element at any index of
`unsafe_get`, and runs the program above. The specification reads
`xs.unsafe_get(i)` as the subscript `xs[i]`, but for a constant index
below zero, which the subscript rejects; such a call gives a copy of the
element, so a `ref` bound to it, a `mut` argument or an implicit copy of
it differ ([#998](https://github.com/pmatos/mojo-grimoire/issues/998)).
The index is always out of range: there the specification fails at run
time, as the compiler's checked build (`-D ASSERT=all`) does, where its
default build does not check
([#910](https://github.com/pmatos/mojo-grimoire/issues/910)).
