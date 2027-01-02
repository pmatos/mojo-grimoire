# A `lambda` that owns a value moved into it, given to a variable (D-0039, provisional)

```
def main():
    var xs: List[Int] = [1, 2]
    var count = lambda {var xs^} -> Int: len(xs)
    print(count())
```

The compiler rejects the variable `count`, since a closure that holds a list
cannot be copied implicitly. It accepts the program with `^` after the
`lambda` in parentheses, and with a nested `def` in its place. In the
specification the closure is a temporary value, which is moved, and the
program prints `2`. The same holds for a `var` argument, a field and an
`Optional`.
