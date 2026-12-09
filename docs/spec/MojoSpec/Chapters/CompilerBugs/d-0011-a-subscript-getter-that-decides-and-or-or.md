# A subscript getter that decides and or or (D-0011, provisional)

```
def main():
    var w = W(True)     # W declares __getitem__, which prints, and __setitem__
    var r = w[0] or False
    print(r)
```

The compiler calls the getter twice, to test the operand and again for the
result. The specification calls it once.
