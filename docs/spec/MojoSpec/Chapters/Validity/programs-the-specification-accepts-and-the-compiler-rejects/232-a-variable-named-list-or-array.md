## A variable named `List` or `Array`

```
def main():
    var Array = 5
    var a: Array[Int, 2] = [1, 2]
    print(a[0], Array)
```

In the compiler a variable named `List` or `Array` makes `List[…]` or
`Array[…]` a subscript of the variable; here it is `arityMismatch`. The
specification reads the type, and prints `1 5`. A ruling is pending
([#232](https://github.com/pmatos/mojo-grimoire/issues/232)).
