# The type of a Boolean range element

```
def main() raises:
    var r = range(True)
    print(-next(r))
```

The compiler rejects this range at instantiation with
`violatedConstraint`. The specification treats its element as a
`Bool` and reports `missingMethod` for negation first. The same
difference occurs with `r.__next__()`, the field `r.end`, the subscript
`r[0]` or the call `r.__getitem__(0)` in place of `next(r)`, even
through a local variable whose type is inferred.
With a plain `Bool` such as `True`, or a variable annotated `Bool`,
both report `missingMethod`
([#239](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7760210944)).
