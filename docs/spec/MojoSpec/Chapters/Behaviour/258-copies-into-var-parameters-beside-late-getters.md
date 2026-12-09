# Copies into var parameters beside late getters

```
def main():
    var x = W(1)        # W declares __getitem__ and __setitem__
    var y = W(7)
    print(gv(y, x[0]))  # gv takes a var W
```

The compiler destroys `y`, last used by its copy into `gv`'s `var`
parameter, right after the copy and before the getter of `x[0]`:
`del W 7`, `get 1 0`. The specification destroys it after the getter
([#258](https://github.com/pmatos/mojo-grimoire/issues/258)).
