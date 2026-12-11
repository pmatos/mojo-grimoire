# A `deinit` parameter of another type

```
struct A:
    def __init__(out self, deinit c: Int):
        pass

def main():
    print(1)
```

The compiler rejects a `deinit` parameter whose type is not the struct's,
in an initializer or a method, as a wrong `self`, `invalidSelf`. The
specification reports it as a wrong convention, `invalidConvention`
([#1019](https://github.com/pmatos/mojo-grimoire/issues/1019)).
