# A copy and a move of one place in the same literal

```
def main():
    var d = C(2)        # C is ImplicitlyCopyable
    var q: List[C] = [d, d^]
    print(len(q))
```

The compiler copies `d`, moves the original into the list, and prints
`2`. The specification destroys `d` once the literal is built, although
the literal moved it, and is stuck there. The same holds for `[d^, d]`,
and for such a literal that is an argument or is assigned
([#1532](https://github.com/pmatos/mojo-grimoire/issues/1532)).
