# The old `self` of a returned value

```
def bump(x: Int) -> Int:
    print("bump", x)
    return x + 1

def main():
    var s = S(9)        # __init__ at 9 returns S(bump(self.n))
    print(s.n)          # __init__ prints "init", __deinit__ "del"
```

The compiler destroys the old `self` after its last use, the read of
`self.n` in the argument of `bump`, before `bump` runs: `init 9`,
`del 9`, `bump 9`, `init 10`, `10`, `del 10`. The specification evaluates the whole
returned expression first, and destroys the old `self` after it:
`init 9`, `bump 9`, `init 10`, `del 9`, `10`, `del 10`. The last use may lie outside
the returned expression too: in

```
ref r = pick(self, o)   # pick returns a reference into o
return S(r.n + 1)
```

the compiler destroys the old `self` at the binding, before the local `o`
dies: `init 9`, `init 100`, `del 9`, `del 100`, `init 101`, `101`, `del 101`; the
specification evaluates the returned value first, so `o` dies before the
old `self`: `init 9`, `init 100`, `del 100`, `init 101`, `del 9`, `101`,
`del 101`. A returned expression that reads `self` through a `ref` bound
to it is the same shape. The values agree in every case
([#673](https://github.com/pmatos/mojo-grimoire/issues/673)).
