# A late subscript that a returned reference points into

```
struct Q(Copyable):
    var n: Int
    def __init__(out self):
        self.n = 5
    def __getitem__(self, i: Int) -> List[Int]:
        return [i, self.n]
    def __setitem__(mut self, i: Int, v: List[Int]):
        self.n = v[0]

def first(a: List[Int], b: Int) -> ref[a] List[Int]:
    return a

def bump(mut k: Int) -> Int:
    k += 1
    return k

def main():
    var k = 1
    var q = Q()
    print(first(q[k], bump(k)))
```

The compiler calls `__getitem__` once `bump` has returned, and prints
`[2, 5]`. The specification gets stuck when a later argument uses last what
the index reads, as `bump(k)` does here
([#1539](https://github.com/pmatos/mojo-grimoire/issues/1539)).
