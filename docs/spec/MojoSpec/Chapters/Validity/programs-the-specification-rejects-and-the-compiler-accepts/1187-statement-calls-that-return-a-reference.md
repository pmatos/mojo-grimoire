## A statement that calls a reference function

```
def f(mut a: S) -> ref [a] S:   # S is Movable
    return a

def main():
    var s = S(1)
    f(s)
```

The compiler warns that the value is unused, and runs. The specification
copies the value, and rejects the statement as `implicitCopy`, also when the
reference points into a temporary argument, such as `pick([1, 2])`
([#1187](https://github.com/pmatos/mojo-grimoire/issues/1187)).
