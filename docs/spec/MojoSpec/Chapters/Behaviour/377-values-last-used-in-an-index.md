# Values last used in an index

```
def main():
    var xs = [10, 20, 30]
    var a = T(1)
    print(xs[pz(a)])    # pz prints "pz" and returns a.v
    print("end")
```

The compiler destroys `a` right after the call in the index: `pz 1`,
`drop 1`, `20`, `end`. The specification destroys it after the subscript:
`pz 1`, `20`, `drop 1`, `end`
([#377](https://github.com/pmatos/mojo-grimoire/issues/377)). In
`xs[rd(d)] = f(7)`, the compiler destroys `d` before it evaluates the value,
and the specification after
([#306](https://github.com/pmatos/mojo-grimoire/issues/306)).
