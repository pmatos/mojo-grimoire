# A function with a function as its parameter given for a bound (D-0043, provisional)

```
def app[F: def[g: def(Int) thin -> Int](Int) -> Int](f: F):
    print(f[step](2))


def twice[g: def(Int) thin -> Int](x: Int) -> Int:
    return g(g(x))


def step(x: Int) -> Int:
    return x + 40


def main():
    app(twice)
```

The compiler rejects `twice` for the bound `F`, whose text is that of the
function. It accepts `twice` for the same type with `thin`, and a `lambda` for
`F`. The specification accepts all of them, and the program prints `82`.
