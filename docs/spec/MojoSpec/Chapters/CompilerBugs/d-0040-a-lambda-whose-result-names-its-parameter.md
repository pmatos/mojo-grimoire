# A `lambda` whose result names its parameter (D-0040, provisional)

```
def main():
    var f = lambda [n: Int](x: Int): Array[Int, n](fill=x)
    print(f[2](7))
```

The compiler fails with a `redeclaration of parameter "n"` in code that it
made itself. With `-> Array[Int, n]` written it accepts the program. The
specification takes the type of the expression as the result, and the program
prints `[7, 7]`.
