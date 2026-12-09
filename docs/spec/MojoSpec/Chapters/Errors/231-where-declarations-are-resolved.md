# Where declarations are resolved

```
def main():
    f(5, mk())
    print(zz)

def f(P: Int, q: P):
    pass
```

The compiler resolves a function's signature when a body first refers to
it, a struct's declaration when a signature names a list or an array of
it, and reports two methods of one signature with the struct's members,
after every free function's body. So its first error can be another one
than the specification's; here it is `valueAsType` at `f`'s signature,
where the specification reports `typeMismatch`
([#231](https://github.com/pmatos/mojo-grimoire/issues/231),
[#359](https://github.com/pmatos/mojo-grimoire/issues/359),
[#360](https://github.com/pmatos/mojo-grimoire/issues/360)).
