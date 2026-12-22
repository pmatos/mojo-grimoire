## Conditional expressions

```
def main():
    var k = 3
    var z = 1 if k > 2 else 2
    print(z)
```

The compiler reads `1 if k > 2 else 2` and prints `1`; the
specification has no conditional expression and rejects the program
([#1753](https://github.com/pmatos/mojo-grimoire/issues/1753)).
