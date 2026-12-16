# An integer lane in a reference call

```
def same(ref x: Int) -> ref[x] Int:
    return x

def main():
    var n = 1
    same(n[0])
```

The compiler accepts this expression statement and the program
finishes silently. The specification rejects it with `notAPlace`.
The same difference occurs for `same(n[0][0])`. Both accept
`_ = same(n[0])` and both print 1 for `ref x = same(n[0])`
followed by `print(x)`.

With `same(x)` in place of that print, the compiler accepts the call
and the specification reports `notAPlace`. This difference also
affects a range. With `var r = range(5)`, the statement `same(r[0])`
itself succeeds in both. The difference arises after binding
`ref x = same(r[0])` and then calling `same(x)`
([#1525](https://github.com/pmatos/mojo-grimoire/issues/1525)).
