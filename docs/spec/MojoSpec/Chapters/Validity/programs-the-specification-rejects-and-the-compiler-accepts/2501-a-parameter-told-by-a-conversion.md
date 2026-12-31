## A parameter told by a conversion

```
def g[T: Copyable & Deinitable & Writable](x: Optional[T]):
    print(x.value())


def main():
    g(3)
    comptime k = 1
```

The argument `3` converts to an `Optional[Int]`, which tells that `T` is `Int`, so the
compiler prints `3`. The specification does so only in a program without
compile-time code, such as the last line. In this one the call is `typeMismatch`. A list of lists for a
`List[List[T]]` is another such argument, and a `lambda` that needs `T` for its types meets
the same gap ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
