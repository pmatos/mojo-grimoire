# An index past the end of a variadic parameter

```
def f(*xs: Int):
    print(xs[len(xs)])


def main():
    f(1, 2)
```

The compiler does not check the index of a parameter `*xs`. The program reads
memory that is not part of `xs`, and prints a number that changes from run to
run. The specification stops the program there, as it does for a list
([#1917](https://github.com/pmatos/mojo-grimoire/issues/1917)). Mojo's authors
have decided against a check
([modular#2864](https://github.com/modular/modular/issues/2864)).
