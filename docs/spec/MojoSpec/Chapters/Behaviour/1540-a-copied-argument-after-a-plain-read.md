# A copied argument after a plain read

```
def iv(a: Int, var c: C): ...

def main():
    var g = C(1)
    var c = C(11)       # C is ImplicitlyCopyable
    iv(g.n, c)
```

The compiler copies `c` and destroys the original before it reads `g.n`,
so `c` dies before `g`. The specification destroys them in argument
order, `g` first
([#1540](https://github.com/pmatos/mojo-grimoire/issues/1540)).
