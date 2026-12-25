# The elements of a list pattern on a struct

```
struct L(Sized):
    def __init__(out self):
        pass

    def __len__(self) -> Int:
        return 2

    def __getitem__(self, i: Int) -> Int:
        print("get", i)
        return i


def main():
    match L():
        case [a, 1]:
            print(a)
        case _:
            print("no")
```

The compiler calls the subscript for each element in the order of the
pattern, and prints `get 0`, `get 1` and `0`. The specification makes the
tests first and takes the elements that names stand for after them, and prints
`get 1` before `get 0`
([#1810](https://github.com/pmatos/mojo-grimoire/issues/1810)).
