# Direct conversions to BFloat16 (D-0030, provisional)

```
def show(x: Float64):
    print(BFloat16(x))

def main():
    show(1.0039062500000002)
```

The compiler prints `1.0078125` by default and `1.0` at `-O0`.
The argument lies one `Float64` step above the midpoint. The
specified cast rounds it up. Storing the input in `Float32`
first puts it on the midpoint, which rounds to the even
neighbour `1.0`.

```
def main():
    for i in range(1,4):
        var x: Float32 = Float32(i) * 2.890493e-39
        print(x, BFloat16(x))
```

Here all six builds printed zero for the three casts. The specified
results are `2.8469e-39`, `5.785636e-39` and `8.632537e-39`, matching
the casts of local variables. Negating the inputs preserves those
magnitudes and changes their sign. The numerical rule is defined
separately from these source programs, whose floating literals are
still a [gap](https://github.com/pmatos/mojo-grimoire/issues/1028).
