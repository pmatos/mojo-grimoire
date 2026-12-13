# Moving a list into a call that writes to its element

```
@fieldwise_init
struct Cell(Movable):
    var n: Int

def take(var cs: List[Cell]) -> Cell:
    return Cell(len(cs))

def main():
    var cs: List[Cell] = [Cell(1)]
    cs[0] = take(cs^)
    print(1)
```

The call takes ownership of the list and builds its result in an
element of that same list. The compiler reports `argumentExclusivity`.
The specification reports `uninitializedUse` at the assignment after
the move. The difference also occurs when `var h = take` precedes
the assignment and the call is `h(cs^)`
([#1272](https://github.com/pmatos/mojo-grimoire/issues/1272)).
