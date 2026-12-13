## Overwriting the only refilled field

```
def main():
    var q = Duo(Tok(1), Tok(2))
    var c = q^
    q.a = Tok(5)
    q.a = Tok(6)
    var k = q.a^
    q = Duo(Tok(8), Tok(9))
    print(c.a.n, k.n, q.a.n)
```

The compiler rejects the move of `q` because it needs `q.b` later.
The specification accepts the two writes to `q.a` and prints
`drop 5`, then `1 6 8` and the remaining drops
([#1141](https://github.com/pmatos/mojo-grimoire/issues/1141)).
