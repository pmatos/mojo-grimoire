# A struct local declared in a nested block and filled field by field (D-0020, provisional)

```
def main():                  # Pair has the fields x: Int and y: Int
    var i = 0
    while i < 2:
        i += 1
        var p: Pair
        p.x = 1
        p.y = 2
        print(p.x, p.y)
    print(i)
```

The compiler crashes on a struct local declared without a value inside a
loop or `if` body and given its fields one by one; in an `if` body with
no `return`, it builds the program at its default level and rejects it
at `-O0`. The specification runs it as the compiler runs the same loop with
`p = Pair(1, 2)` in place of the two field stores. It prints `1 2`, `1 2`, `2`.
Replacing the `while` and its counter with `for _ in range(2):` and
omitting `print(i)` gives the same crash at both levels. The specification
prints `1 2` twice ([#1029](https://github.com/pmatos/mojo-grimoire/issues/1029)).
A local left
with only some of its fields set at the end of its block is rejected, as
for any variable that ends partly built (D-0003)
([#793](https://github.com/pmatos/mojo-grimoire/issues/793)).
