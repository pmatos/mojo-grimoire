## An initializer receiver with another name

```
struct T(Copyable):
    var n: Int

    def __init__(out t: T, k: Int):
        t.n = k


def main():
    var u = T(7)
    print(u.n)
```

The compiler accepts `t` as the initializer's receiver. The program
prints `7`. The specification requires the name `self` in an initializer
and rejects this declaration with `invalidSelf`
([#1227](https://github.com/pmatos/mojo-grimoire/issues/1227)).
