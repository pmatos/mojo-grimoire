## An assignment to the rest of a list

```
def main():
    var xs = [1, 2, 3]
    match xs:
        case [_, *rest]:
            rest = xs[0:1]
            print(len(rest))
        case _:
            pass
```

The compiler rejects the assignment, since `rest` is a name for a part that
cannot be changed as a whole. The specification takes the view that `rest`
stands for as a variable, and prints `1`
([#1810](https://github.com/pmatos/mojo-grimoire/issues/1810)).
