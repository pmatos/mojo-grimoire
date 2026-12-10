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
The compiler also types an operand of `not`, `and` or `or` in `ref r = e`
in full before it binds the value: `ref r = not s.k()`, where `s` has no
method `k`, is "'S' value has no attribute 'k'", and an argument of the
wrong count there is "unexpected argument". The specification reports
`notAReference` for both, and before an operand's own error it reports
only a callee whose signature fails.
