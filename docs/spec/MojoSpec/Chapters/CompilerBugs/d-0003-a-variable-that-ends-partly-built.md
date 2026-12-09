# A variable that ends partly built (D-0003, provisional)

```
def main():
    var t: Two      # Two has fields a and b, each a Res that prints on drop
    t.a = Res(1)
    print(t.a.id)
```

The compiler prints `1`, then runs the destructors of both fields, `b`
included, which was never set. The specification rejects a variable that
may end with only some of its fields set, however it got there, as the
compiler already does for a field moved out: `partiallyDestroyed`.
