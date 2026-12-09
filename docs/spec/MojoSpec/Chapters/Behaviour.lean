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
compiler, or, where it awaits a ruling, record that the compiler is wrong.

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

Other orders of an assignment's old value differ too: one read through an
alias, as in `ref r = a; a = first(r, b)`, one copied into a `var`
parameter, and a field of `self` in `__init__` beside a temporary
([#453](https://github.com/pmatos/mojo-grimoire/issues/453)).

# A field given a value on one branch only

```
    def __init__(out self, k: Int):    # V has fields a and b of type C
        if k > 0:
            self.a = C(1)
            print("a", self.a.id)
        self.b = C(3)
        print("mid")
        self.a = C(4)
```

For `V(1)` the compiler destroys the first value of `self.a` right after
its last use: `a 1`, `drop 1`, `mid`. The specification destroys it when
the new value is stored: `a 1`, `mid`, `drop 1`. A field of a local
variable that one branch fills is the same shape
([#775](https://github.com/pmatos/mojo-grimoire/issues/775)).

# A field moved out on one branch only

```
def f(k: Int):
    var w = W(C(1), C(2))
    print("go", w.a.id)
    if k > 0:
        var t = w.a^
        print("moved", t.id)
    else:
        print("kept")
    w.a = C(10)
```

For `f(0)` the compiler destroys the old `w.a` at the start of the `else`
branch, after its last use on that path: `go 1`, `drop 1`, `kept`. The
specification destroys it when the new value is stored: `go 1`, `kept`,
`drop 1` ([#798](https://github.com/pmatos/mojo-grimoire/issues/798)).

# Fields of `self` read by the value that replaces one of them

```
    def __deinit__(deinit self):    # fields a: Res, then b: Inner
        self.b.r = pick(self.b.r, self.a)
```

The compiler destroys the two fields in the order the call reads them,
`self.b.r` and then `self.a`: `pick 2 1`, `drop res 2`, `drop res 1`. The
specification destroys `self.a` first
([#799](https://github.com/pmatos/mojo-grimoire/issues/799)).

# A loop that replaces a field

```
def f(var w: W):    # W has fields a and b of type C
    var i = 0
    while i < 2:
        w.a = C(10 + i)
        print("it", w.a.id)
        i += 1
    print("end")
```

For `f(W(C(1), C(2)))` the compiler destroys `w.b` three times and each
new `w.a` twice: `drop 1`,
`it 10`, `drop 10`, `drop 2`, `drop 10`, `it 11`, `drop 11`, `drop 2`,
`drop 11`, `drop 2`, `end`. The specification destroys each value once:
`drop 1`, `it 10`, `drop 10`, `it 11`, `drop 11`, `drop 2`, `end`. Whether
the compiler is wrong here, as in the loop of D-0015, awaits a ruling
([#776](https://github.com/pmatos/mojo-grimoire/issues/776)).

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
([#685](https://github.com/pmatos/mojo-grimoire/issues/685)).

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

# The old `self` of a returned value

```
def bump(x: Int) -> Int:
    print("bump", x)
    return x + 1

def main():
    var s = S(9)        # __init__ at 9 returns S(bump(self.n))
    print(s.n)          # __init__ prints "init", __deinit__ "del"
```

The compiler destroys the old `self` after its last use, the read of
`self.n` in the argument of `bump`, before `bump` runs: `init 9`,
`del 9`, `bump 9`, `10`, `del 10`. The specification evaluates the whole
returned expression first, and destroys the old `self` after it:
`init 9`, `bump 9`, `del 9`, `10`, `del 10`. The last use may lie outside
the returned expression too: in

```
ref r = pick(self, o)   # pick returns a reference into o
return S(r.n + 1)
```

the compiler destroys the old `self` at the binding, before the local `o`
dies: `init 100`, `del 9`, `del 100`, `init 101`, `101`, `del 101`; the
specification evaluates the returned value first, so `o` dies before the
old `self`: `init 100`, `del 100`, `init 101`, `del 9`, `101`,
`del 101`. A returned expression that reads `self` through a `ref` bound
to it is the same shape. The values agree in every case
([#673](https://github.com/pmatos/mojo-grimoire/issues/673)).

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
