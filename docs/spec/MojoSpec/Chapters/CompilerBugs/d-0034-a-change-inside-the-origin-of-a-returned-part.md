# A change inside the origin of a returned part (D-0034, provisional)

```
@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]
    var b: List[Int]

def f(ref a: W) -> ref [a] List[Int]:
    return a.x

def main():
    var w = W([1], [2])
    ref r = f(w)[0]
    w.x = [5]
    print(r)
```

The compiler takes `f(w)` to be `w` itself, and `r` to be an element of
`w` by name. A change of `w.x`, the list that really holds the element,
leaves `r` valid, and the program prints freed memory: a different number
on each run at the default level, and `5` with `-O0`.

The signature says only that `f(w)` lies somewhere in `w`, so the
specification rejects the use of `r` (`invalidatedReference`) after any
change inside `w`, `w.b.append(4)` included. A store into another element
of the same list through `f(w)` itself leaves `r` valid. Argument
exclusivity goes by origin in the same way. When `f` returns a part `w.a`
that has a list field `xs`, the compiler accepts `two(f(w).xs, w.b.xs)`,
where `two` takes both lists `mut`, since by name the first is `w.xs`.
The specification rejects it (`argumentExclusivity`): `f(w).xs` may be
`w.b.xs`.
