# Inner indices of an assigned Int element

```
def low(mut ys: List[Int]) -> Int:
    ys.append(5)
    return 5

def main():
    var k = 7
    var ys: List[Int] = [0, 0]
    ref r = ys[0]
    k[r][0] = low(ys)
    print(k)
```

The compiler reads `r` after the value and reports
`invalidatedReference`. The specification reads only the last index then,
so it accepts the program, which prints `5`.

The same holds for a value moved away: in `k[w.n][0] = eat(w^)`, the
compiler reads `w.n` after the move and reports `uninitializedUse`. The
specification accepts the statement.

In `k[i] += zero(i)`, where `zero` sets `i` to 0, the compiler also reads the
old element with the new `i`. The specification reads it with the old one,
so with `i = 1` it fails with `indexOutOfBounds`
([#1566](https://github.com/pmatos/mojo-grimoire/issues/1566)).
