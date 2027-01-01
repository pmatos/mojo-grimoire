## A function in brackets given to a bound

```
def f(x: Int) raises:
    print(x)


def h[F: def(Int) raises -> None](g: F) raises:
    g(1)


def check[g: def(Int) raises thin]() raises:
    h(g)


def main() raises:
    check[f]()
```

A parameter in brackets of a function type is a value of that type, as a
variable is, and no such value has the type that `F` asks for. The compiler
rejects `h(g)` as `typeMismatch`. The specification takes the
function that `g` stands for, and prints `1`. It rejects the same call with a
variable, a field or a conditional expression
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
