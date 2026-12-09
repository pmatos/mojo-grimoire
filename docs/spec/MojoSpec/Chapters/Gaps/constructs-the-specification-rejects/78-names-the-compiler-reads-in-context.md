## Names the compiler reads in context

```
def main():
    var mut = 3
    _: Int = 4
    print(mut)
```

The compiler reads `mut`, `out`, `deinit` and `raises` as names outside a
convention, and accepts an annotated discard `_: T = e`; the specification
reserves the four words and has no annotated discard
([#78](https://github.com/pmatos/mojo-grimoire/issues/78),
[#401](https://github.com/pmatos/mojo-grimoire/issues/401)). It reads `_`
as a variable, where the compiler reads it as a discard pattern
([#399](https://github.com/pmatos/mojo-grimoire/issues/399)), and it
always reads `Int`, `Bool`, `None`, `List` and `Array` as the builtin
types, even when the program declares a struct of that name
([#452](https://github.com/pmatos/mojo-grimoire/issues/452)).
