## An argument named as in the trait

```
trait T:
    comptime V: Copyable
    def f(mut self, a: Int) raises -> Self.V:
        ...


@fieldwise_init
struct S(T):
    comptime V = Int
    def f(mut self, b: Int) raises -> Int:
        return 7


def g[X: T](mut x: X, mut y: Int) raises -> X.V:
    return x.f(a=y)


def main() raises:
    var s = S()
    var i = 1
    print(g(s, i))
```

A call through a bound follows the names that the trait writes. The method
of the struct calls its parameter `b`, and the compiler still takes `a=y`
and prints `7`. The specification does too, unless the
signature in the trait names a member such as `Self.V`: then it looks for
the name in the struct's method, and gives `arityMismatch`
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
