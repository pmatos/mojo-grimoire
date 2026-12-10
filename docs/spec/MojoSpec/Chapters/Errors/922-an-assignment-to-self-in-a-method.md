# An assignment to `Self` in a method

```
struct S:
    var a: Int

    def __init__(out self):
        self.a = 1

    def m(self):
        Self = 1

def main():
    print(1)
```

The compiler reports an assignment without `var` to `Self` in a method,
which names the struct, as `immutablePlace`, as it does for the struct's
own name. The specification reports `unknownVariable`
([#922](https://github.com/pmatos/mojo-grimoire/issues/922)).
