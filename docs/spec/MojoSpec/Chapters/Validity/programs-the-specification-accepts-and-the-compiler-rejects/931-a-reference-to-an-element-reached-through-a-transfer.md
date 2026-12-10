## A reference to an element reached through a transfer

```
def main():
    var xs: List[Int] = [1, 2]
    ref r = xs^.__getitem__(0)
    r = 5
    print(xs[0])
```

The compiler passes `xs^` to the getter of a list as a value that cannot
be changed, so a reference to its element cannot be changed either, and
the assignment is `immutablePlace`. The specification lets a reference
bound to an element reached through $`q\hat{}`, as `xs^.__getitem__(0)`
or `p^.xs[0]`, change it as a reference to a field of $`q\hat{}` may, and
prints `5`
([#931](https://github.com/pmatos/mojo-grimoire/issues/931)).
