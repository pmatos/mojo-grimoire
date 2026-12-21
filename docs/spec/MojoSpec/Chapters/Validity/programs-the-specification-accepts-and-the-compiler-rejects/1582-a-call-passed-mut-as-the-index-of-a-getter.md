## A call passed `mut` as the index of a getter

```
struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut i: Int) -> Int:
        return self.a

    def __setitem__(mut self, mut i: Int, v: Int):
        self.a = v


def f(a: Int) -> Int:
    return a


def main():
    var s = S()         # S's getter takes its index mut
    s[f(4)] += 1
    print(s.a)
```

The compiler rejects `s[f(4)] += 1`, as the result of `f` is not
mutable. The specification passes it `mut` and prints `1`
([#1582](https://github.com/pmatos/mojo-grimoire/issues/1582)).
