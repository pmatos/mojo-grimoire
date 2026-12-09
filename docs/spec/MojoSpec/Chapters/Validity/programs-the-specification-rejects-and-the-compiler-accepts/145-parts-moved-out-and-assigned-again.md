## Parts moved out and assigned again

```
def main():
    var q = Quad(Duo(Tok(1), Tok(2)), Duo(Tok(3), Tok(4)))
    var c = q.a^
    q.a.a = Tok(5)
    var k = q.a.a^
    q.a = Duo(Tok(8), Tok(9))
    print(c.a.n, k.n, q.a.a.n)
```

The compiler accepts a part moved out whole, refilled, emptied again and
assigned whole, and a struct built field by field and wholly moved out on
one path while it is assigned whole on the other. The specification
rejects both as `partiallyDestroyed`
([#145](https://github.com/pmatos/mojo-grimoire/issues/145),
[#156](https://github.com/pmatos/mojo-grimoire/issues/156)).
