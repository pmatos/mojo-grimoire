## `op=` through a getter whose index holds a getter

```
def main():
    var m = M()         # M and MR declare __getitem__ and __setitem__
    var mr = MR()       # MR's take their list ref
    var ys: List[Int] = [4, 6]
    mr[[m[ys]]] += ys[0]
    print(mr.a)
```

The compiler prints `get 3`, `mrget 1`, `mrset 1 4` and `4`. The
specification rejects `op=` and a store through a getter whose index
is, or holds, another late getter as `notAList`, and a literal index
of a list as `typeMismatch`. It also rejects `op=` through a getter
that takes an `Int` index `var` as `uninitializedUse`, and a setter
called by name, `s.__setitem__([ys[0]], m[ys])`, as
`invalidatedReference`, where the compiler runs both
([#1582](https://github.com/pmatos/mojo-grimoire/issues/1582)).
