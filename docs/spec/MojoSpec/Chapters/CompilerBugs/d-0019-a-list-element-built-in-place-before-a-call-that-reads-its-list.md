# A list element built in place before a call that reads its list (D-0019, provisional)

```
def lfirst(l: List[T], b: T) -> T:    # T prints init and del with its n
    print("lfirst", l[0].n, b.n)
    return T(l[0].n + b.n)

def main():
    var b = T(5)
    var l: List[T] = [T(1), T(2)]
    l[0] = lfirst(l, b)
```

The compiler builds the call's result in the element's place: it destroys
`l[0]` before `lfirst` runs, and `lfirst` then reads the destroyed
element through `l`, so it prints `del 1` before `lfirst 1 5`. The same
happens through `ref r = l[0]; r = lfirst(l, b)`, for a field of an
element, for a struct that holds the list, and for a list passed `mut`.
The specification destroys the old element when the new value is stored,
after the call has read the list, as the compiler does when the call is
nested in the value or reads another element of the list: `lfirst 1 5`,
`init 6`, `del 5`, `del 1`
([#453](https://github.com/pmatos/mojo-grimoire/issues/453)).
