import VersoManual

open Verso.Genre Manual

/-!
The divergences of Appendix A where the compiler has a bug: one entry per
decision-log entry that is not a pin and is not resolved
(`docs/conformance/decision-log.md`, `docs/decisions/spec.md#appendix-a`).
-/

#doc (Manual) "Divergences where the compiler has a bug" =>
%%%
tag := "compiler-bugs"
%%%

In each program below the compiler at the reference version has a bug,
and the specification says what the fixed compiler does. Each entry names
its entry in mojo-grimoire's decision log, which gives the evidence. A
ruling marked provisional may change once it has been discussed with
Modular.

# A store into a list element after a call that grows the list (D-0002)

```
def bump(mut xs: List[Int]) -> Int:
    xs.append(7)
    return 5

def main():
    var xs: List[Int] = [1, 2]
    xs[0] = bump(xs)
    print(xs[0], len(xs))
```

The compiler locates `xs[0]` before the call, which reallocates the list,
so its store is lost and it prints `1 3`. The specification locates the
element again once the value is computed, and prints `5 3`.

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

# A struct cycle through a list (D-0006)

```
struct Node(Movable):
    var children: List[Node]
    def __init__(out self):
        self.children = List[Node]()
```

The compiler rejects `Node` with "has non-'Deinitable' type", and accepts
it once `Node` declares a `__deinit__`. The specification accepts every
cycle of structs with a list on it, since a list has a fixed size, and
rejects a cycle with no list as `recursiveStruct`.

# A range whose start and end lie 2^63 apart (D-0008, provisional)

```
def main():
    print(List[Int](range(-1, 9223372036854775807, 9223372036854775807)))
```

The compiler aborts while it reserves the list's size, which overflows.
The specification builds the list, `[-1, 9223372036854775806]`.

# An index of an Int other than 0 (D-0009, provisional)

```
def main():
    var k = 7
    print(k[1])
```

The compiler ignores the index of an `Int`, and prints `7`. The
specification checks it as the index of an array of length 1: a constant
index out of range is `constantIndexOutOfBounds`, and a computed one stops
the run with `indexOutOfBounds`.

# One-element arrays beside a printing destructor (D-0010, provisional)

```
def get(h: H) -> Int:       # H prints "del" when destroyed
    return h.n

def main():
    var h = H(1)
    var g = H(2)
    print([get(h)] == [get(g)], [get(h)] < [get(g)])
```

An optimized build of the compiler compares the two arrays as equal and
prints `True False`
([#235](https://github.com/pmatos/mojo-grimoire/issues/235)). The specification compares the elements, and prints
`False True`, as the compiler does at `-O0`.

# A subscript getter that decides and or or (D-0011, provisional)

```
def main():
    var w = W(True)     # W declares __getitem__, which prints, and __setitem__
    var r = w[0] or False
    print(r)
```

The compiler calls the getter twice, to test the operand and again for the
result. The specification calls it once.

# An assignment of a variable to itself (D-0012, provisional)

```
def main():
    var o = T(4)        # T is ImplicitlyCopyable and prints when destroyed
    o = o
    print(o.n)
```

The compiler destroys the old value of `o` before it copies it, and reads
a destroyed value. The specification copies the value first, then destroys
the old one, and prints `del T 4`, `4`, `del T 4`.

# Nested one-element arrays at -O3 (D-0013, provisional)

```
def main():
    var e = [[[1]]]
    var z = [[[0]]]
    print(e > z, e == z)
```

At its default level, `-O3`, the compiler prints `False False`. The
specification compares the elements, and prints `True False`, as the
compiler does at the lower levels.

# A wrong-length literal under a short-circuited or (D-0014, provisional)

```
def main():
    var t = True
    print(t or ([1] != [[1, 2, 3]]))
```

From `-O1` up the compiler runs the program and prints `True`; at `-O0` it
rejects it. The specification rejects it, `noMatchingInit`, as every level
rejects the comparison on its own.

# A while loop that reassigns what its test reads (D-0015, provisional)

```
def main():
    var a = Res(1, True)    # Res prints its id when destroyed
    var i = 0
    while a.go:
        a = Res(10 + i, i < 1)
        i += 1
    print("after", i)
```

The compiler destroys each value assigned in the body twice, and the next
test reads a destroyed value. The specification destroys each value once,
after the test's last read of it: `drop 1`, `drop 10`, `drop 11`,
`after 2`.

# A `@fieldwise_init` struct whose `__init__` takes a `mut` field (D-0016, provisional)

```
@fieldwise_init
struct S:
    var x: Int
    def __init__(out self, mut x: Int):
        self.x = 7
```

The compiler crashes. The specification rejects the struct as
`duplicate`, as the compiler does when the parameter is `x: Int` or
`var x: Int`: the struct declares its fieldwise initializer twice.

# A list element passed mutably beside its list (D-0017, provisional)

```
def bump(mut w: W, xs: List[W]):    # W has a field n: Int
    w.n += 10
    print(xs[0].n)

def main():
    var xs: List[W] = [W(1), W(2)]
    bump(xs[0], xs)
    print(xs[0].n)
```

The compiler accepts the call. At its default level the callee's read of
the list misses the write it has just made through the element, and it
prints `1` and `11`; at `-O0` it prints `11` and `11`. The same holds for
an element passed through a `ref` whose origin is mutable. The
specification rejects the call as `argumentExclusivity`, as the compiler
does an element of an array beside its array. It does not yet read origin
parameters, and will reject the `ref` form once it does
([#557](https://github.com/pmatos/mojo-grimoire/issues/557)). An element
passed to a `ref` that cannot be written through stays valid beside its
list.
