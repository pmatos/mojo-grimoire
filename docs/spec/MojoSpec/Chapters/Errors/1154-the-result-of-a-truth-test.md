# The result of a truth test

```
@fieldwise_init
struct S(Movable):
    var x: Int

    def __bool__(self) -> Int:
        return self.x


def main():
    if S(1):
        print(1)
```

Here `__bool__` returns an `Int`. The compiler reports `missingMethod`
for `__mlir_bool__` on that result. The specification requires a `Bool`
and reports `typeMismatch`. The same difference occurs in a `while`
condition and when `__bool__` returns `None`
([#1154](https://github.com/pmatos/mojo-grimoire/issues/1154)).
