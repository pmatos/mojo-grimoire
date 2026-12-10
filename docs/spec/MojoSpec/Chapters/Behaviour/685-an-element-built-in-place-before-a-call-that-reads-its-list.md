# An element built in place before a call that reads its list

```
def main():
    var l: List[T] = [T(10), T(20)]
    ref r = l[0]
    r = peek_list(l)    # peek_list prints l[0].n and returns T(900)
```

The compiler destroys `l[0]` once the call's operands are read and builds
the result there, so the callee reads the destroyed element:
`init 10`, `init 20`, `drop 10`, `peek_list 10`, `init 900`, `drop 900`,
`drop 20`. The specification destroys the old element when the new value is
stored: `init 10`, `init 20`, `peek_list 10`, `init 900`, `drop 10`,
`drop 900`, `drop 20`, and never reads a destroyed value. The same holds
for a field of an element and for a struct that holds the list
([#685](https://github.com/pmatos/mojo-grimoire/issues/685)). The human
ruled on the same shape on
[#453](https://github.com/pmatos/mojo-grimoire/issues/453), as D-0019,
with this order.
