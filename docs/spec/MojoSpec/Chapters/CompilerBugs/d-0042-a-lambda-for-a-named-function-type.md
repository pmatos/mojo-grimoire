# A `lambda` without types for a function type given by a name (D-0042, provisional)

```
comptime Fold = def(Int, Int) thin -> Int


def fold(a: Int, b: Int, merge: Fold) -> Int:
    return merge(a, b)


def main():
    print(fold(1, 2, lambda x, y: x + y))
```

The compiler rejects the `lambda`, which gets no types from `Fold`. It
accepts it when `merge` has the type `def(Int, Int) thin -> Int` itself, and
for a variable of the type `Fold`. In the specification the name is the type
that it stands for, and the program prints `3`. The same holds for a name that
bounds the type of the parameter.
