# An integer lane in a reference call

```
def same(ref x: Int) -> ref[x] Int:
    return x

def main():
    var n = 1
    ref x = same(n[0])
    same(x)
```

The compiler accepts the last statement and the program
finishes silently. The specification rejects it with `notAPlace`.
Both accept `same(n[0])` itself, `_ = same(n[0])` and `print(x)` in place of the last statement.

The same difference occurs with the element of a range,
`ref x = same(r[0])` where `var r = range(5)`
([#1525](https://github.com/pmatos/mojo-grimoire/issues/1525)).
