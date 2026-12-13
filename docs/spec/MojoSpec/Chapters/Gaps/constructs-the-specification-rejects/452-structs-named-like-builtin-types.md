## Structs named like builtin types

```
@fieldwise_init
struct List(Movable):
    var b: Bool


def show(x: List):
    print(x.b)


def main():
    show(List(True))
```

The compiler resolves the type of `x` to the declared struct and prints
`True`. The specification expects an element type after `List` and
rejects this program. It reads `Int`, `Bool`, `List` and `Array` in type
annotations as builtin types even when a struct has that name
([#452](https://github.com/pmatos/mojo-grimoire/issues/452)).
