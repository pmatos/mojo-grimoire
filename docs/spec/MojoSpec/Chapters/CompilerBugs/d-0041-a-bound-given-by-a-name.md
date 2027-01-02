# A function bounded by a `comptime` name given for a function type (D-0041, provisional)

```
comptime Shown = Writable & Copyable


def app[F: def[T: Writable & Copyable](T) -> None](f: F):
    f("a")


def show[T: Shown](x: T):
    print(x)


def main():
    app(show)
```

The compiler rejects `show`, whose bound is a name for the one that the
function type writes. It accepts a function that writes the bound where the
type has the name. In the specification the name is what it stands for, and
the program prints `a`.
