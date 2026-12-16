# A copy into an element from a call

```
@fieldwise_init
struct W(Copyable):
    var id: Int

    def __deinit__(deinit self):
        print("del", self.id)

def same(ref w: W) -> ref[w] W:
    print("same", w.id)
    return w

def main():
    var u = W(2)
    var ws: List[W] = [W(1)]
    ws[0] = same(u).copy()
    print("end")
```

The compiler runs `same` before it destroys the old element, so it prints
`same 2` and then `del 1`. The specification destroys the old element first
([#1569](https://github.com/pmatos/mojo-grimoire/issues/1569)).
