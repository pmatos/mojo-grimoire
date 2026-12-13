## The result of `__mlir_i1__`

```
@fieldwise_init
struct T(Copyable):
    var n: Int

    def __mlir_i1__(self):
        pass

def main():
    print(1)
```

The compiler requires the result of this method to be `__mlir_type.i1`.
The specification checks its operand count alone and prints `1`
([#1172](https://github.com/pmatos/mojo-grimoire/issues/1172)).
