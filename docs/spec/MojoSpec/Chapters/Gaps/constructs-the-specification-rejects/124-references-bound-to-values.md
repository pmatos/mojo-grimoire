## References bound to values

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
The specification rejects this binding as `notAReference`.

The same gap applies to a copied integer. For example, after
`var r = range(3)` the compiler accepts `ref x = r.end.copy()`,
`ref x = r[1].copy()` and `ref x = r[1][0].copy()` and lets the program
change `x` independently of the range. The specification rejects
each binding as `notAReference`.
A copy of the range itself, as in
`ref x = r.copy()`, already has independent mutable storage in both.

An `Int` that a call gives, as `len(xs)` or `xs.byte_length()` does, has
no memory for a reference to point into. The compiler reports
`ref r = xs.byte_length()` as "'Int' doesn't have a memory origin", the
class `escapingReference`; the specification reports `notAReference`.

For `var r = range(4)`, both report `escapingReference` for
`ref n = len(r)` and `ref n = r.__len__()`. An outer call on the
result, as in `ref n = len(len(r))`, takes an `Int`. The compiler
reports `escapingReference` there and `unknownVariable` for
`ref n = len(r.__len__(ghost))`. The specification reports
[`notAReference` for both](https://github.com/pmatos/mojo-grimoire/issues/124#issuecomment-7778584360),
as for `ref n = len(7)` and `ref n = len(ghost)`.

The compiler also types an operand of `not`, `and` or `or` in `ref r = e`
in full before it binds the value: `ref r = not s.k()`, where `s` has no
method `k`, is "'S' value has no attribute 'k'", and an argument of the
wrong count there is "unexpected argument". The specification reports
`notAReference` for both, and before an operand's own error it reports
only a callee whose signature fails.
