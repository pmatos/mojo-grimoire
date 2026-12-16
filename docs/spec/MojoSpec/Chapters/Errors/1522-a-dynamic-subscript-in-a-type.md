# A dynamic subscript in a type

```
@fieldwise_init
struct S(Movable):
    var x: Int

    def __getitem__(self, i: Bool) -> Int:
        return self.x

def main():
    var List = S(1)
    var Array = range(5)
    var i = True
    var x: Array[List[i], 1]
```

The inner getter accepts the Boolean index. The specification reports
`valueAsType` for its result in the annotation. The compiler reports
“cannot use a dynamic value in subscript”, a diagnostic whose class is
unsettled. It reports the same error with `var Array = 5`. Without
the binding of `Array`, both give `valueAsType`
([#1522](https://github.com/pmatos/mojo-grimoire/issues/1522)).
