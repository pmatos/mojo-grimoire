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
