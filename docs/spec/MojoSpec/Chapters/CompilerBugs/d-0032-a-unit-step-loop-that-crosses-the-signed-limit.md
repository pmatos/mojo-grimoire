# A unit-step loop that crosses the signed limit (D-0032, provisional)

```
def main():
    var r=range(0,1)
    r.start=9223372036854775807
    r.end=-9223372036854775807
    for x in r: print(x)
```

The compiler prints nothing by default. At `-O0` and `-O1` it prints
`9223372036854775807` and then `-9223372036854775808`. The same
difference occurs with `range(1)` and a write to `curr` in place of
`start`.

The specified loop visits both values. The first step wraps to the
signed minimum and the second reaches the excluded end. Taking the
two elements with `next` gives this order at every optimization level.
So does adding a conditional break that would run only on a fourth
iteration.
