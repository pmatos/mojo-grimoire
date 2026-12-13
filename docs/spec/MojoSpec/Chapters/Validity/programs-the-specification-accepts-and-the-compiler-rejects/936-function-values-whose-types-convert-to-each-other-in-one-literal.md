## Function values whose types convert to each other in one literal

```
def inc(x: Int) -> Int:
    return x + 1

def neg(y: Int) -> Int:
    return -y

def main():
    var fs = [inc, neg]
    print(fs[1](1))
```

The compiler merges the types of the elements of a literal with no type
expected, and rejects two function types that differ only in their
parameter names as an "ambiguous merge". The specification gives the
literal its first element's type, converts the second to it, and accepts
the program
([#936](https://github.com/pmatos/mojo-grimoire/issues/936)).
