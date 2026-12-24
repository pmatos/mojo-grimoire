# An assignment to a subscript of a method

```
struct S:
    def m(self):
        pass


def main():
    S.m[0] = 1
```

The compiler reports an assignment to a subscript of a method that is used on
its struct's name as `immutablePlace`, as it does an assignment to the method.
The specification reports `notAList`
([#1248](https://github.com/pmatos/mojo-grimoire/issues/1248)). An assignment
to a method of a value, such as `s.m = 1`, is `immutablePlace` too, where the
specification reports `unknownAttribute`.
