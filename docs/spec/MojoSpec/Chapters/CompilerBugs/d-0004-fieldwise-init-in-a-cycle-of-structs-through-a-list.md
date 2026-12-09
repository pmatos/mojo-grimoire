# `@fieldwise_init` in a cycle of structs through a list (D-0004)

```
@fieldwise_init
struct B(Movable):
    var a: A

struct A(Movable):
    var bs: List[B]
    def __init__(out self): self.bs = List[B]()

def main():
    var a = A()
    a.bs.append(B(A()))
    print(len(a.bs))
```

The compiler rejects the program with "non-'Deinitable' type", but accepts
it with `B`'s initializer written by hand. The specification accepts both,
and prints `1`.
