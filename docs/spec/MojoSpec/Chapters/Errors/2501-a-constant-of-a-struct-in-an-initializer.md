# A constant of a struct in an initializer

```
struct Mode(TrivialRegisterPassable):
    var value: Int
    comptime read = Self(0)

    def __init__(out self, value: Int):
        self.value = value


struct Options(TrivialRegisterPassable):
    var mode: Mode

    def __init__(out self):
        self.mode = Mode.read


def main():
    comptime x = Options()
    print(x.mode.value)
```

The compiler prints `0`. The model stops, since the computation of `Mode.read` for the
initializer of `Options` does not end there. It gives `0` when the initializer calls `Mode(0)` instead, or when
the running program has used `Mode.read` before
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
