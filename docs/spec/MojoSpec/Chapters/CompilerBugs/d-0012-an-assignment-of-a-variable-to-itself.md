# An assignment of a variable to itself (D-0012, provisional)

```
def main():
    var o = T(4)        # T is ImplicitlyCopyable and prints when destroyed
    o = o
    print(o.n)
```

The compiler destroys the old value of `o` before it copies it, and reads
a destroyed value. The specification copies the value first, then destroys
the old one, and prints `del T 4`, `4`, `del T 4`.

The same holds when the value is the target reached through a returned
reference, as in `a = pick(a, b, True)` with
`pick(ref a: T, ref b: T, f: Bool) -> ref [a, b] T` returning `a`: the
compiler destroys the old `a` at the store, before it copies the value
through the reference. The specification copies first, then destroys the
old `a`, then `b`, which the reference may point into.
