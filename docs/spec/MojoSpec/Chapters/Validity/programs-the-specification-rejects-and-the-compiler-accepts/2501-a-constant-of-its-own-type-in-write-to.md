## A constant of its own type in write_to

```
struct Color(ImplicitlyCopyable, Writable):
    var v: Int
    comptime RED = Color(0)

    def __init__(out self, v: Int):
        self.v = v

    def write_to(self, mut w: Some[Writer]):
        w.write("red" if self.v == Self.RED.v else "green")


def main():
    print(Color(1), Color.RED)
```

The compiler prints `green red`. The specification takes the constant `RED`, whose value is a `Color`, for one
that needs itself when `write_to` uses it, and rejects the program as `recursiveStruct`. When `write_to` calls
another method that uses it, the program is outside the subset. In a method that
`print` does not call, such as `__eq__`, the constant works in both
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
