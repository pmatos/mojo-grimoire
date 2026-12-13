# Overwriting the only initialized field

```
def main():
    var q: Duo
    q.a = Tok(5)
    q.a = Tok(6)
    var k = q.a^
    q = Duo(Tok(8), Tok(9))
    print(k.n, q.a.n)
```

The compiler destroys `Tok(5)` and then a field that never held a value,
printing an unpredictable number before `6 8`. The specification prints
`drop 5` and gets stuck destroying the uninitialized value
([#1141](https://github.com/pmatos/mojo-grimoire/issues/1141)).
