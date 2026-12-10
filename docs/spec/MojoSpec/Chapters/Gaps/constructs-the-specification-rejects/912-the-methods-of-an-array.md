## The methods of an array

```
def main():
    var a = [1, 2]
    print(a.__len__(), a.__contains__(2))
```

The compiler's `Array` has methods such as `__len__`, `__getitem__` and
`__contains__`, and prints `2 True`. The specification gives an array its
comparisons alone
([#912](https://github.com/pmatos/mojo-grimoire/issues/912)).
