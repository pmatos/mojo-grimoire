# A `var` capture whose type is an associated type of a parameter (D-0036, provisional)

```
trait Source:
    comptime Item: ImplicitlyCopyable & Deinitable & Writable

    def get(self) -> Self.Item:
        ...


@fieldwise_init
struct Number(Source):
    comptime Item = Int
    var n: Int

    def get(self) -> Int:
        return self.n


def run[S: Source](source: S):
    var item = source.get()

    def show() {var item}:
        print(item)

    show()


def main():
    run(Number(3))
```

The compiler rejects the closure, since the type of `item` is `S.Item`. It
accepts `{imm item}`, and a tuple that holds `item` in place of it. The
specification captures a variable of such a type as any other, and the
program prints `3`. The same holds for `{var item^}`, for `{var}`, for a
`lambda {var item}` and for a variable of type `Self.Item` in a default method.
