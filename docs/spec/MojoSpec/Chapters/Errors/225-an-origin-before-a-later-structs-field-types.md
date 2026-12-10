# An origin before a later struct's field types

```
def f(r: R, x: Int) -> ref [x] Int:
    return x

@fieldwise_init
struct R(Movable):
    var y: Nope

def main():
    pass
```

The compiler reports the `read` $`\mathsf{Int}` in the origin,
`escapingReference`, before the unknown type of a field of a struct that
the signature names and that is declared after it. The specification
reports `unknownVariable` at the struct
([#225](https://github.com/pmatos/mojo-grimoire/issues/225)).
