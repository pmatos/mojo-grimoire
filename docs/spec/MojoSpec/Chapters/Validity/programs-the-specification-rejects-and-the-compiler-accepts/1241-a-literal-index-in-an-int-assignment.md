## A literal index in an Int assignment

```
def main():
    var n: Int = 5
    n[[0]][0] += 1
    print(n)
```

The compiler accepts the one-element literal `[0]` as an index and
prints `6`. The specification rejects this assignment with `notAList`.
The same gap occurs with `n[[0]][0] = n[[0]][0] + 1`. Both indices
denote zero. With `n[0][0]`, both forms print `6` as specified
([#1241](https://github.com/pmatos/mojo-grimoire/issues/1241)).
