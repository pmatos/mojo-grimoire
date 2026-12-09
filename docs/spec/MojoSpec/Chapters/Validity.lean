import VersoManual

open Verso.Genre Manual

/-!
The divergences of Appendix A in which the specification and the compiler
disagree on whether a program is valid
(`docs/decisions/spec.md#appendix-a`). Each entry is an open conformance
gap; the PR that closes it removes the entry.
-/

#doc (Manual) "Divergences in which programs are valid" =>
%%%
tag := "divergences-validity"
%%%

In each program below the specification is wrong: it accepts a program
that the compiler rejects, or rejects one that the compiler accepts. The
issue that each entry links will bring the specification in line with the
compiler. Some wait for a ruling, which the entry says.

# Programs the specification accepts and the compiler rejects

## A list element built through a `ref` parameter

```
def pick(ref a: List[List[Int]], ref b: List[Int]) -> ref [a, b] List[Int]:
    return b

def f(mut xss: List[List[Int]], ref ys: List[Int]):
    xss[0] = List[Int](pick(xss, ys))

def main():
    var xss: List[List[Int]] = [[1], [2]]
    var ys: List[Int] = [5]
    f(xss, ys)
    print(xss)
```

The compiler counts a reference with a `ref` parameter among its origins
as passed mutably, so building a result into an element of `xss` from a
reference that may point into `xss` is `argumentExclusivity`. The
specification prints `[[5], [2]]`
([#139](https://github.com/pmatos/mojo-grimoire/issues/139)).

## References invalidated by a later operand

The compiler reads the first element of a bare literal only once the
later operands are evaluated, and rejects `[sel(xs[0], y), grow(xs)]`
where `grow` appends to `xs`; the specification accepts it
([#140](https://github.com/pmatos/mojo-grimoire/issues/140)). It reads
a call that returns a reference inside a nested literal late too, and
rejects `var q: List[List[Int]] = [[same(v[0])], grow(v)]`, where `same`
returns a reference to its argument; the specification accepts it
([#308](https://github.com/pmatos/mojo-grimoire/issues/308)). So it
does for the nested literal of `List[u]([...])`, and rejects
`List[Array[Int, 1]]([[w[0]], bump(w)])` where `bump` changes `w`; the
specification accepts it
([#759](https://github.com/pmatos/mojo-grimoire/issues/759)).

## A place used after a typed literal transfers it

```
def main():
    var b: List[Int] = [1]
    var q: List[List[Int]] = [b^]
    print(b)
```

The compiler rejects the use of `b` after the literal moves it, and a
second `b^` beside `[[b[0]], b^]` as an argument; the specification
accepts both, and their runs get stuck
([#758](https://github.com/pmatos/mojo-grimoire/issues/758)).

## A field of `self` in `__deinit__` moved out and refilled

```
@fieldwise_init
struct Keep(Movable):
    var a: Pt       # Pt has two Int fields, x and y
    var b: Pt

    def __deinit__(deinit self):
        var k = self.a^
        self.a.x = 1
        self.a.y = 2
        print(k.x, self.a.x)
```

The compiler rejects the destructor: `self.a` is never whole again. The
specification rejects the same shape outside a destructor, but accepts it
here ([#152](https://github.com/pmatos/mojo-grimoire/issues/152)).

## A `mut` `Int` parameter in a reference's origin

```
def get(mut s: Int) -> ref [s] Int:
    return s
```

The compiler rejects the origin, since a value used by value, such as an
`Int` or a `TrivialRegisterPassable` struct, passed `mut` or `var` has no
origin that a reference may keep: `escapingReference`. The specification
accepts it, though it rejects such a value passed `read` in an origin
([#225](https://github.com/pmatos/mojo-grimoire/issues/225)).

## Declarations the compiler checks without a use

```
@fieldwise_init
struct T(Copyable):
    var n: Int
    def __iadd__(mut self, k: Int) -> Int:
        return 1
```

The compiler rejects an in-place operator method whose result is not
`None`, the operator methods of the wrong number of operands beyond those
the specification checks, and a second `__init__` or `__deinit__` of one
signature. The specification accepts each
([#200](https://github.com/pmatos/mojo-grimoire/issues/200),
[#215](https://github.com/pmatos/mojo-grimoire/issues/215),
[#419](https://github.com/pmatos/mojo-grimoire/issues/419)).

## Returning a local that cannot be copied implicitly

```
def f() -> T:       # T is Movable, not ImplicitlyCopyable
    var r = T(7)
    return r
```

The compiler copies a returned local, so a `T` that cannot be copied
implicitly is `implicitCopy`, and must be returned as `r^`. The
specification moves the local out, and accepts it
([#249](https://github.com/pmatos/mojo-grimoire/issues/249)).

## A variable named `List` or `Array`

```
def main():
    var Array = 5
    var a: Array[Int, 2] = [1, 2]
    print(a[0], Array)
```

In the compiler a variable named `List` or `Array` makes `List[…]` or
`Array[…]` a subscript of the variable; here it is `arityMismatch`. The
specification reads the type, and prints `1 5`. A ruling is pending
([#232](https://github.com/pmatos/mojo-grimoire/issues/232)).

## A name `_` that a declaration binds

```
def main():
    var _: Int = 5
    print(_)
```

The compiler reads `var _: T = e`, `var _: T` and `ref _ = e` as discard
patterns that bind nothing, so a later read of `_` is `unknownVariable`,
and it rejects this program. It also rejects `_` as the name of a
function, a struct or a field. The specification binds `_` in each, and
prints `5` here. It also rejects two such declarations in one scope as
`duplicate`, where the compiler accepts them, and a bare `var _` as
`invalidType`, where the compiler gives `unknownVariable`
([#756](https://github.com/pmatos/mojo-grimoire/issues/756),
[#770](https://github.com/pmatos/mojo-grimoire/issues/770)).

## A replaced field that dies inside a value assigned whole on another path

```
def f(k: Int):
    var q = Q(P(C(1), C(2)), C(3))    # q.p has fields r and s
    print("go", q.p.r.id)
    q.p.r = C(10)
    if k > 0:
        q.p = P(C(20), C(21))
    print("c", q.c.id)
    q.p.r = C(30)
    usep(q.p)
```

The compiler rejects the program: the value `C(10)` of `q.p.r` dies at
its last use, out of the middle of `q.p`, which the other path assigns
whole ("destroyed out of the middle of a value"). The specification
accepts it
([#800](https://github.com/pmatos/mojo-grimoire/issues/800)).

# Programs the specification rejects and the compiler accepts

## A nested literal beside a later literal that transfers its place

```
@fieldwise_init
struct T(ImplicitlyCopyable, Movable):
    var n: Int

def main():
    var t = T(1)
    var q = [[t], [t^]]
    print(q[0][0].n, q[1][0].n)
```

The compiler builds `[t]` before `[t^]` moves `t`, and prints `1 1`.
The specification rejects it as $`\mathsf{uninitializedUse}`, and the
same literal with the type `List[List[T]]` gets stuck
([#308](https://github.com/pmatos/mojo-grimoire/issues/308)).

## An untyped literal of a list transfer and a list literal

The compiler infers `List[List[Int]]` for `[b^, [b[0]]]`, with `b` a
`List[Int]`, and `print([b^, [b[0]]])` prints `[[1], [1]]`; the
specification rejects it as $`\mathsf{typeMismatch}`
([#760](https://github.com/pmatos/mojo-grimoire/issues/760)).

## `p^` passed to a `read` parameter

```
def rd(s: S) -> Int:
    return s.k

def main():
    var s = S(7)
    print(rd(s^))
    print(s.k)
```

The compiler borrows `s` for a `read` parameter, warns that the transfer
has no effect, and prints `7` twice. The specification moves `s`, and
rejects the last line as `uninitializedUse`
([#84](https://github.com/pmatos/mojo-grimoire/issues/84)).

## Literal elements converted to the first element's type

```
def main():
    var ys: List[Int] = [1, 2]
    var a = List[List[Int]]([ys.copy(), [3]])
    print(a)
```

The compiler takes the element type of a literal argument of `List[T](…)`
from its first element, and converts later literal elements to it. The
specification rejects the program
([#138](https://github.com/pmatos/mojo-grimoire/issues/138)).

## Parts moved out and assigned again

```
def main():
    var q = Quad(Duo(Tok(1), Tok(2)), Duo(Tok(3), Tok(4)))
    var c = q.a^
    q.a.a = Tok(5)
    var k = q.a.a^
    q.a = Duo(Tok(8), Tok(9))
    print(c.a.n, k.n, q.a.a.n)
```

The compiler accepts a part moved out whole, refilled, emptied again and
assigned whole, and a struct built field by field and wholly moved out on
one path while it is assigned whole on the other. The specification
rejects both as `partiallyDestroyed`
([#145](https://github.com/pmatos/mojo-grimoire/issues/145),
[#156](https://github.com/pmatos/mojo-grimoire/issues/156)).

## The initializer of a struct with no fields

```
struct E(Movable):
    def __init__(out self):
        pass
```

The compiler accepts it. The specification rejects it as
`uninitializedAtExit`, since nothing initializes `self`
([#161](https://github.com/pmatos/mojo-grimoire/issues/161)).

## `not` of an `Int`, and of a struct whose `__bool__` gives no `Bool`

```
def main():
    print(not 1)
```

The compiler prints `False`. For a struct whose `__bool__` returns an
`Int`, `not s` applies `__invert__` to that `Int`, so it prints `-3` when
`__bool__` returns `2`. The specification rejects both as `typeMismatch`
([#179](https://github.com/pmatos/mojo-grimoire/issues/179),
[#420](https://github.com/pmatos/mojo-grimoire/issues/420)).

## A `deinit self` `__bool__` in `and` and `or`

```
@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int
    def __bool__(deinit self) -> Bool:
        return self.n != 0

def main():
    var a = T(0)
    var b = T(2)
    var res = a or b
    print(res.n)
```

The compiler consumes a copy of the operand to test it, and prints `2`.
The specification rejects the `deinit self` as `invalidConvention`
([#361](https://github.com/pmatos/mojo-grimoire/issues/361)).

## A place as an expression statement

```
def main():
    var a = M(1)        # M is Movable
    a
    print(a.n)
```

The compiler reads the place without copying it, warns that the value is
unused, and runs. The specification copies it, and rejects the statement
as `implicitCopy` ([#400](https://github.com/pmatos/mojo-grimoire/issues/400)).

## Errors in code that never runs

```
def bad() -> Int:
    var k: Int = [1, 2]
    return k

def main():
    var x: Int
    if False:
        print(x)
    print(1)
```

The compiler reports an error of instantiation only in a function that
`main` instantiates, and, at any optimization level, not in code of it
after a `return` or under `if False:`. It reports no use of an uninitialized
value in code that cannot run either; it prints `1`. The specification rejects `bad` as
`noMatchingInit`, and the read of `x` as `uninitializedUse`
([#264](https://github.com/pmatos/mojo-grimoire/issues/264); the second
waits for a ruling, [#265](https://github.com/pmatos/mojo-grimoire/issues/265)).
A wrong-length literal under `t and …`, with `t` a variable that holds
`False`, or in an `if` branch whose condition is false only when the
program runs, runs at `-O1` and above and is rejected at `-O0`, as in
D-0014; the specification rejects it, and a ruling is pending
([#346](https://github.com/pmatos/mojo-grimoire/issues/346)).
