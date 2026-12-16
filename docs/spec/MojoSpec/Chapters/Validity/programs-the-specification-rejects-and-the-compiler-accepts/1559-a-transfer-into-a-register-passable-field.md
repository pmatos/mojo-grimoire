## A transfer into a register-passable field

```
@fieldwise_init
struct Q(ImplicitlyCopyable, RegisterPassable):
    var n: Int

@fieldwise_init
struct P(Movable):
    var a: Q

def main():
    var q = Q(1)
    var p = P(q^)
    print(p.a.n, q.n)
```

The field's struct is register-passable and needs no destruction, so the
compiler borrows the argument, warns that the transfer has no effect, and
prints `1 1`. The specification moves `q` and reports `uninitializedUse`
([#1559](https://github.com/pmatos/mojo-grimoire/issues/1559)).
