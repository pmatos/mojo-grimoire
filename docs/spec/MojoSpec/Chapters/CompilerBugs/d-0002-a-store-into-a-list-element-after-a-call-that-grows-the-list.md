# A store into a list element after a call that grows the list (D-0002)

```
def bump(mut xs: List[Int]) -> Int:
    xs.append(7)
    return 5

def main():
    var xs: List[Int] = [1, 2]
    xs[0] = bump(xs)
    print(xs[0], len(xs))
```

The compiler locates `xs[0]` before the call, which reallocates the list,
so its store is lost and it prints `1 3`. The specification locates the
element again once the value is computed, and prints `5 3`.
