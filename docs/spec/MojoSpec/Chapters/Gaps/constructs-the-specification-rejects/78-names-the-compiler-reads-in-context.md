## Names the compiler reads in context

```
def main():
    var mut = 3
    print(mut)
```

The compiler reads `mut`, `out`, `deinit` and `raises` as names outside a
convention; the specification reserves the four words
([#78](https://github.com/pmatos/mojo-grimoire/issues/78)). The
specification always reads `Int`, `Bool`, `None`, `List` and `Array` as
the builtin types, even when the program declares a struct of that name
([#452](https://github.com/pmatos/mojo-grimoire/issues/452)).
