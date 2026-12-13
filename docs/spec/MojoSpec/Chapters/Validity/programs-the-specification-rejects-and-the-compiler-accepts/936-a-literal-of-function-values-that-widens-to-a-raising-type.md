## A literal of function values that widens to a raising type

```
def inc(x: Int) -> Int:
    return x + 1

def boom(x: Int) raises -> Int:
    return x

def main():
    var fs = [inc, boom]
    print(1)
```

The compiler merges the types of the elements of a literal with no type
expected: a function that does not raise converts to a raising type, so
the literal has `boom`'s type. The specification gives the literal its
first element's type, to which `boom` does not convert, and rejects the
program
([#936](https://github.com/pmatos/mojo-grimoire/issues/936)).
