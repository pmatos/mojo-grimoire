# An assignment to a method used on its struct's name

```
struct S:
    def m(self):
        pass


def main():
    S.m = 1
```

The compiler reports an assignment to a method used on its struct's name,
or to a subscript of one, as `immutablePlace`, and reports a field of
one, such as `S.m.y`, as having no attributes. The specification reports
`unknownVariable`
([#1248](https://github.com/pmatos/mojo-grimoire/issues/1248)).
