# A `where` clause that is lost when the function is passed on (D-0038, provisional)

```
def app[F: def[w: Int](Int) -> Int](f: F) -> Int:
    return f[0](3)


def k[w: Int](x: Int) -> Int where w > 0:
    return w * x


def main():
    print(app(k))
```

The compiler accepts the call `app(k)` and prints `0`, though `k` asks for
`w > 0`. It rejects the same function for the type
`def[w: Int](Int) thin -> Int`. The specification rejects it for both with
`typeMismatch`. A clause that holds whatever the parameters are, such as
`where True`, is no hindrance.
