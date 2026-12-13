## A receiver with another name

```
@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(t: T, k: Int) -> Int:
        return t.n + k

def main():
    var u = T(7)
    print(u.swap(2))
```

The compiler accepts `t` as the receiver of type `T`. The program
prints `9`, as it also does with `T.swap(u, 2)`. The specification
requires the name `self` and rejects both calls with `invalidSelf`
([#1128](https://github.com/pmatos/mojo-grimoire/issues/1128)).
