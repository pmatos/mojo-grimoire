## A struct emptied on one branch

```
def main():
    var c = flag()
    var t: Two
    if c:
        t.a = Res(3)
        t.b = Res(4)
        var x = t.a^
        var y = t.b^
        print(x.id, y.id)
    else:
        t = Two(Res(5), Res(6))
    print("end")
```

One branch builds `t` field by field and moves both fields out. The
other assigns `t` whole. The compiler accepts the program with either
result of `flag()`. The specification rejects it as `partiallyDestroyed`
([#156](https://github.com/pmatos/mojo-grimoire/issues/156)).
