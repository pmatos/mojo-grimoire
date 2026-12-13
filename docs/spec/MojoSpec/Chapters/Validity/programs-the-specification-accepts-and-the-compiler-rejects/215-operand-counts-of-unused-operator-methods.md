## Operand counts of unused operator methods

```
@fieldwise_init
struct T(Copyable):
    var n: Int
    def __truediv__(self) -> Int:
        return 1

def main():
    print(1)
```

The compiler requires two operands for `__truediv__`, even when no
expression uses it. The specification accepts this declaration and
prints `1`. Several other operator methods also lack an operand count
check ([#215](https://github.com/pmatos/mojo-grimoire/issues/215)).
