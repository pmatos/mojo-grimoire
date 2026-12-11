## A list's getter called by name as a place

```
def main():
    var xs: List[Int] = [1, 2]
    xs.__getitem__(0) = 9
    print(xs[0])
```

The compiler lets `xs.__getitem__(i)` and `xs.unsafe_get(i)` stand
wherever the subscript `xs[i]` does: assigned, changed in place,
transferred, indexed or before a field or a method, and so on an array,
for `a.__getitem__(i)` and `a.unsafe_get(i)`. The specification reads the
call as the subscript only where it is a value
([#913](https://github.com/pmatos/mojo-grimoire/issues/913)), and
`a.unsafe_get(i)` as a call that gives a reference, which may be bound with
`ref` but is not a target of an assignment
([#1010](https://github.com/pmatos/mojo-grimoire/issues/1010)).
