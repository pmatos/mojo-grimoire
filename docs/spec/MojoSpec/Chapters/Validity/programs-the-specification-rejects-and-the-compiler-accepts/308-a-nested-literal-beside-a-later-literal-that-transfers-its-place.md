## A nested literal beside a later literal that transfers its place

```
@fieldwise_init
struct T(ImplicitlyCopyable, Movable):
    var n: Int

def main():
    var t = T(1)
    var q = [[t], [t^]]
    print(q[0][0].n, q[1][0].n)
```

The compiler builds `[t]` before `[t^]` moves `t`, and prints `1 1`.
The specification rejects it as $`\mathsf{uninitializedUse}`
([#308](https://github.com/pmatos/mojo-grimoire/issues/308)). With the
type `List[List[T]]`, both build `[t]` first and print `1 1`.
