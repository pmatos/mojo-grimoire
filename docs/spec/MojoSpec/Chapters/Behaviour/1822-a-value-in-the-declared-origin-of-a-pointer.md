# A value in the declared origin of a pointer

```
def main():
    var a = T(1)          # T prints when it is made and destroyed
    var b = T(2)
    print(a.n, b.n)
    print("w")
    var p: Pointer[T, origin_of(a, b)] = Pointer(to=b)
    print("x")
    a = T(41)
    print(p[].n)
```

The compiler destroys the first value of `a` before it prints `w`. It is
assigned again before `p` is used, and the declaration of `p` uses only what `p`
points to there. The specification takes the declaration for a use of all of
the declared origin, and destroys the value after it. When nothing uses `p`
again, both destroy the value after the declaration
([#1822](https://github.com/pmatos/mojo-grimoire/issues/1822)).
