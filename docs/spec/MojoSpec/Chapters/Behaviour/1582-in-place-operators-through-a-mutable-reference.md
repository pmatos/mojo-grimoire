# In-place operators through a mutable reference

```
def main():
    var t = T()         # __getitem__(ref self, i) -> ref[self] Int prints
    t[0] += 1           # "tget", and __setitem__ prints "tset"
    print(t.a)
```

The compiler calls the getter once, after the value, and changes the
element through the reference it returns, with no call of the setter:
`tget 0`, `1`. A struct element must declare the in-place operator itself.
The specification does not yet pass such a reference to the operator, and
rejects the subscript as `notAList`, as for any other use of a subscript of
a struct as a place
([#1582](https://github.com/pmatos/mojo-grimoire/issues/1582)).
