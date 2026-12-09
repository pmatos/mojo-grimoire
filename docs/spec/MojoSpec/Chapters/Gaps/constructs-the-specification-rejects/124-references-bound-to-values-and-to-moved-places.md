## References bound to values and to moved places

```
def mk() -> List[Int]:
    return [1, 2]

def main():
    ref r = mk()
    r.append(3)
    print(r)
```

The compiler binds `ref r = e` to a temporary when `e` is a value, to `a`
for `ref r = a^`, and to a place whose value was moved away; the
specification binds a reference only to an initialized place or to a call
that returns a reference
([#124](https://github.com/pmatos/mojo-grimoire/issues/124),
[#102](https://github.com/pmatos/mojo-grimoire/issues/102),
[#132](https://github.com/pmatos/mojo-grimoire/issues/132)).
