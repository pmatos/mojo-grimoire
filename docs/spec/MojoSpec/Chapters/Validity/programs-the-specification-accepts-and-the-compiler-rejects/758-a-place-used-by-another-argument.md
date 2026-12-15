## A place that a literal argument transfers, used by another argument

```
def show(q: List[List[Int]], b: List[Int]):
    print(q, b)

def main():
    var b: List[Int] = [1]
    show([b^], b)
```

The compiler builds the literal, which moves `b`, before it reads the
second argument, and rejects the program, also with `b^` as the second
argument. The specification accepts both, and their runs get stuck
([#758](https://github.com/pmatos/mojo-grimoire/issues/758)).
