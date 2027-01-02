# A floating-point number in an `expect` at compile time

```
from std.sys.intrinsics import expect


def main():
    comptime x = expect[1.5](2.5)
    print(x)
```

The specification rejects every instance of `expect` for a floating-point number, as `violatedConstraint`. The
compiler rejects only one that the running program has, and prints `2.5` here
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
