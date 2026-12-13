## References bound to values and transfers

```
def mk() -> List[Int]:
    return [1, 2]

def main():
    ref r = mk()
    r.append(3)
    print(r)
```

The compiler binds `ref r = e` to a temporary when `e` is a value
([#124](https://github.com/pmatos/mojo-grimoire/issues/124)).
For `ref r = a^`, where `a` is a local list, it binds `r` to `a` itself
([#102](https://github.com/pmatos/mojo-grimoire/issues/102)).
The specification accepts a place or a call that returns a reference
and rejects both of these bindings.

An `Int` that a call gives, as `len(xs)` or `xs.byte_length()` does, has
no memory for a reference to point into. The compiler reports
`ref r = xs.byte_length()` as "'Int' doesn't have a memory origin", the
class `escapingReference`; the specification reports `notAReference`.

The compiler also types an operand of `not`, `and` or `or` in `ref r = e`
in full before it binds the value: `ref r = not s.k()`, where `s` has no
method `k`, is "'S' value has no attribute 'k'", and an argument of the
wrong count there is "unexpected argument". The specification reports
`notAReference` for both, and before an operand's own error it reports
only a callee whose signature fails.
