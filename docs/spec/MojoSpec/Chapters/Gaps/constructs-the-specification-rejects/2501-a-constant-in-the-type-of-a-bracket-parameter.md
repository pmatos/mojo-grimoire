## A constant in the type of a bracket parameter

```
def dim(n: Int) -> Int:
    return n

comptime N = dim(3)

def first[v: SIMD[DType.int32, N + 1]]() -> Int:
    return Int(v[0])

def main():
    print(first[SIMD[DType.int32, N + 1](6)]())
```

The compiler prints `6`. The specification rejects a parameter in brackets whose type needs a constant of the
file, when a function gives the value of that constant. It also rejects a field whose type needs a constant that a
static method of the same struct gives, as in `var xs: Array[Int, N]` in a struct `A`, where `N` is `A.two(2)`
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
