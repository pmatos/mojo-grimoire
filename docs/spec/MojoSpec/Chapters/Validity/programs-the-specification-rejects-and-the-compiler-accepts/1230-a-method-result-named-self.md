## A method result named `self` or written without a type

```
@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(out self: Int, t: T):
        self = t.n


def main():
    var u = T(7)
    print(u.swap())
```

The compiler accepts `self` as an integer result. This program prints
`7`. The specification rejects it with `invalidSelf`. Conversely, in
`def swap(self, out r):` with body `r = None`, the compiler accepts
`r` with no type annotation. The specification requires its type and
rejects that declaration as a syntax error
([#1230](https://github.com/pmatos/mojo-grimoire/issues/1230)).
