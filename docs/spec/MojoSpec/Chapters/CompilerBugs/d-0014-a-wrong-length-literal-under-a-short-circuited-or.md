# A wrong-length literal under a short-circuited or (D-0014, provisional)

```
def main():
    var t = True
    print(t or ([1] != [[1, 2, 3]]))
```

From `-O1` up the compiler runs the program and prints `True`; at `-O0` it
rejects it. The specification rejects it, `noMatchingInit`, as every level
rejects the comparison on its own. The same holds under a variable that holds
`False` on the left of `and`, and in a branch or a loop that only the value of a
variable rules out. A literal on the left is another matter: every level runs
`print(True or ([1] != [[1, 2, 3]]))`, and so does the specification.
