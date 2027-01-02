# Two unnamed parameters in a function type (D-0044, provisional)

```
def app[F: def[Int, Int](Int) -> Int](f: F):
    print(f[2, 3](4))


def line[a: Int, b: Int](x: Int) -> Int:
    return a * x + b


def main():
    app(line)
```

The compiler rejects the type as a second definition of the name `''`. It
accepts a function type with one unnamed parameter. The specification accepts
any number of parameters with no name, each given by its position, and the
program prints `11`.
