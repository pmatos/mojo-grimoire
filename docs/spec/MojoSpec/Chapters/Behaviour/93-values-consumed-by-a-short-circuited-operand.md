# Values consumed by a short-circuited operand

```
def main():
    var a = Pair(Res(1), 7)
    var c = pick(True)
    var b = c or a^.take_plus(0) > 0
    print(b)
    print("after")
```

When `or` or `and` short-circuits, the compiler destroys at once the value
that the right operand would have consumed: `drop 1`, `True`, `after`. The
specification destroys it when the function returns: `True`, `after`,
`drop 1` ([#93](https://github.com/pmatos/mojo-grimoire/issues/93)).
