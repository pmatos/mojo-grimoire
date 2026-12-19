# The source of a copy beside a subscript stored back

```
def main():
    var s = S()         # its getter prints "sget" and its index; it has a setter
    var k = K(7)        # its destructor prints "del K" and its field
    eat(s[1], k)        # eat(mut x: Int, var k: K) adds 1 to x and prints both
    print(s.a)
```

`s[1]` is passed `mut` and stored back through the setter, and `k` is
copied for the `var` parameter. The compiler destroys `k`, whose last use
is that copy, before the getter of `s` runs: `del K 7`, `sget 1`,
`eat 1 7`, `del K 7`, `sset 1 1`, `1`. The specification runs the getter
first: `sget 1`, `del K 7`, then the same lines
([#1582](https://github.com/pmatos/mojo-grimoire/issues/1582)).
