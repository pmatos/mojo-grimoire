# One-element arrays beside a printing destructor (D-0010, provisional)

```
def get(h: H) -> Int:       # H prints "del" when destroyed
    return h.n

def main():
    var h = H(1)
    var g = H(2)
    print([get(h)] == [get(g)], [get(h)] < [get(g)])
```

An optimized build of the compiler compares the two arrays as equal and
prints `True False`
([#235](https://github.com/pmatos/mojo-grimoire/issues/235)). The specification compares the elements, and prints
`False True`, as the compiler does at `-O0`.
