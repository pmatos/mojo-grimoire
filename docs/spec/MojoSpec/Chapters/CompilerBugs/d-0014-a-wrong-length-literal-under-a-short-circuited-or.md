# A wrong-length literal under a short-circuited or (D-0014, provisional)

```
def main():
    var t = True
    print(t or ([1] != [[1, 2, 3]]))
```

From `-O1` up the compiler runs the program and prints `True`; at `-O0` it
rejects it. The specification rejects it, `noMatchingInit`, as every level
rejects the comparison on its own.
