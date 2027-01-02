# A list of functions as a default value or a constant (D-0037, provisional)

```
def inc(x: Int) -> Int:
    return x + 1


def run(steps: List[def(Int) thin -> Int] = [inc]) -> Int:
    return steps[0](1)


def main():
    print(run())
```

The compiler builds the program, which crashes when it calls `steps[0]`. A
constant `comptime L: List[def(Int) thin -> Int] = [inc]` crashes the program
in the same way. The specification gives the list that is written, and the
program prints `2`, as it does when the list is an argument, and when an
`Array` takes its place.
