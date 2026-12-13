## An untyped receiver of `__new__`

```
@fieldwise_init
struct T(Copyable):
    var n: Int

    def __new__(self):
        pass

def main():
    print(1)
```

The compiler requires an argument type here. With `self: T` it reports
that the receiver has type `None`. The specification accepts either
declaration and prints `1`
([#1173](https://github.com/pmatos/mojo-grimoire/issues/1173)).
