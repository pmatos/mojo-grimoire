# Reference getters in a literal argument

```
def ls(a: List[C]):
    print(a[0].n, a[1].n)

def main():
    var v = V(1)        # v[0] adds 1 to v.c.n and returns a reference to v.c
    ls([v[0], v[0]])
```

The compiler calls both getters before it copies the elements, and
prints `3 3`. The specification copies the first element before the
second call, and prints `2 3`
([#1550](https://github.com/pmatos/mojo-grimoire/issues/1550)).
