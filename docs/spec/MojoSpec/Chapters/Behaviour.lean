import VersoManual

open Verso.Genre Manual

/-!
The divergences of Appendix A in which a program that both the
specification and the compiler accept runs differently
(`docs/decisions/spec.md#appendix-a`). Each entry is an open conformance
gap; the PR that closes it removes the entry.
-/

#doc (Manual) "Divergences in what a program does" =>
%%%
tag := "divergences-behaviour"
%%%

In each program below the specification and the compiler accept the
program, and its run differs: mostly in when a value is destroyed, which a
destructor that prints makes visible. In every example, a struct's
`__deinit__` prints `drop`, `del` or `cdel` and the value's number. The
issue that each entry links will bring the specification in line with the
compiler.

# Values last used in an index

```
def main():
    var xs = [10, 20, 30]
    var a = T(1)
    print(xs[pz(a)])    # pz prints "pz" and returns a.v
    print("end")
```

The compiler destroys `a` right after the call in the index: `pz 1`,
`drop 1`, `20`, `end`. The specification destroys it after the subscript:
`pz 1`, `20`, `drop 1`, `end`
([#377](https://github.com/pmatos/mojo-grimoire/issues/377)). In
`xs[rd(d)] = f(7)`, the compiler destroys `d` before it evaluates the value,
and the specification after
([#306](https://github.com/pmatos/mojo-grimoire/issues/306)).

# Old values replaced by an assignment

```
def main():
    var h = Holder(Res(1, True), 5)
    print("go", h.r.go)
    print("mid")
    h.r = Res(10, False)
    print("after", h.r.id)
```

The compiler destroys a field's old value right after its last use:
`go True`, `drop 1`, `mid`. The specification destroys it at the
assignment: `go True`, `mid`, `drop 1`
([#396](https://github.com/pmatos/mojo-grimoire/issues/396)). When the
value is built in place, as in `hs[0] = mk(9)` or `x = mk(5)`, the
compiler destroys the old value before `mk` runs, and the specification
after ([#309](https://github.com/pmatos/mojo-grimoire/issues/309)); the
same holds through a `ref` bound to a field, through a sibling `ref` of
one name, and for `q = d.copy()`
([#444](https://github.com/pmatos/mojo-grimoire/issues/444)). Other orders
of an assignment's old value differ too: one read through an alias, as in
`ref r = a; a = first(r, b)`, one copied into a `var` parameter, and a
field of `self` in `__init__` beside a temporary
([#453](https://github.com/pmatos/mojo-grimoire/issues/453)).

# The `self` of `__init__` assigned whole

```
    def __init__(out self, k: Int, var x: Res, var y: Res):
        ...
        self.show()
        print(t.id)
        self = Mk(-1, x^, y^)
```

The compiler destroys the old `self` right after its last use,
`self.show()`; the specification destroys it at `self = Mk(…)`
([#162](https://github.com/pmatos/mojo-grimoire/issues/162)).

# Values consumed by a short-circuited operand

```
def main():
    var a = Pair(Res(1), 7)
    var c = pick(True)
    var b = c or a^.take_plus(0) > 0
    print(b)
    print("after")
```

When `or` or `and` short-circuits, the compiler destroys at once the value
that the right operand would have consumed: `drop 1`, `True`, `after`. The
specification destroys it when the function returns: `True`, `after`,
`drop 1` ([#93](https://github.com/pmatos/mojo-grimoire/issues/93)).

# Copies into var parameters beside late getters

```
def main():
    var x = W(1)        # W declares __getitem__ and __setitem__
    var y = W(7)
    print(gv(y, x[0]))  # gv takes a var W
```

The compiler destroys `y`, last used by its copy into `gv`'s `var`
parameter, right after the copy and before the getter of `x[0]`:
`del W 7`, `get 1 0`. The specification destroys it after the getter
([#258](https://github.com/pmatos/mojo-grimoire/issues/258)).

# Receivers moved beside late getters

```
def main():
    var c = C(1)            # C.consume takes var self
    var v = V(7)            # V.__getitem__ adds 100 to its mut C argument
    print(c^.consume(v[c]))
```

The compiler moves `c` into `self` after the getter of `v[c]` has run, and
prints `cc 101 7`, then `108`. The specification moves it first, and
prints `cc 1 7`, then `8`
([#572](https://github.com/pmatos/mojo-grimoire/issues/572)).

# Returned locals and parameters

```
def f(b: T) -> T:       # T is ImplicitlyCopyable
    var r = T(7)
    return r
```

The compiler copies a returned local, then destroys it, so it prints one
more `del T 7` than the specification, which moves the local out
([#249](https://github.com/pmatos/mojo-grimoire/issues/249)). The same
holds for a `var` parameter returned as `return a`
([#453](https://github.com/pmatos/mojo-grimoire/issues/453)).

# Values kept by a returned reference

```
def f(var p: C):
    var l = C(7)
    var y = cfirst(p, l)    # cfirst returns a reference into its first argument
    print("after", y.id)
```

The compiler destroys the local `l` first and the kept parameter `p`
second: `cdel 7`, `cdel 1`. The specification destroys `p` first
([#422](https://github.com/pmatos/mojo-grimoire/issues/422)). A subscript
read late through a getter and passed as the origin argument of a call
that returns a reference lives, in the compiler, until the reference's
last use; the specification destroys it when the call returns
([#378](https://github.com/pmatos/mojo-grimoire/issues/378)).

# Expression statements

```
def main():
    var a = mk(1)
    same(a)             # same returns a reference to its argument
    print("x")
    same(mk(2))
    print("y")
```

The compiler destroys nothing for an expression statement that returns a
reference: `mk 1`, `x`, `mk 2`, `drop 2`, `y`, `drop 1`. The specification
destroys `a` at the statement, and the temporary twice
([#379](https://github.com/pmatos/mojo-grimoire/issues/379)). A place of
an `ImplicitlyCopyable` type as an expression statement is read in place
by the compiler, and copied and destroyed by the specification, which
prints one more `del` ([#400](https://github.com/pmatos/mojo-grimoire/issues/400)).

# The element places of a literal operand

```
def main():
    var g = G(1)              # G is @fieldwise_init with var n: Int;
                              # it declares __getitem__, __setitem__ and __deinit__
    print([g.n], bump_g(g))   # bump_g takes mut G
    print("after")
```

The compiler destroys `g` right after the literal is built, before
`print` writes: `bump 2`, `del 2`, `[2] 2`, `after`. The specification
reads the same values but destroys `g` after the statement's output:
`bump 2`, `[2] 2`, `del 2`, `after`
([#657](https://github.com/pmatos/mojo-grimoire/issues/657)). Before #644
the specification destroyed `g` while the literal still read it, and
printed `[1] 2`.

# Arithmetic on literals

```
def main():
    print((4611686018427387904 * 4) == 0)
```

The compiler evaluates an expression made only of literals at full
precision, and prints `False`. The specification wraps it to 64 bits, and
prints `True` ([#433](https://github.com/pmatos/mojo-grimoire/issues/433)).

# The element of an `Int` bound to a reference

```
def same(ref a: Int) -> ref [a] Int:
    return a

def main():
    var k = 7
    ref r = same(k[0])
    k = 9
    print(r)
```

The compiler binds `r` to a temporary copy of `k[0]`, and prints `7`. The
specification binds it to `k`, and prints `9`
([#222](https://github.com/pmatos/mojo-grimoire/issues/222)).
