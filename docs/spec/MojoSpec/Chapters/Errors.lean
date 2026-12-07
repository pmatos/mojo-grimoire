import VersoManual

open Verso.Genre Manual

/-!
The divergences of Appendix A in which the specification and the compiler
both reject a program, with different errors
(`docs/decisions/spec.md#appendix-a`). Each entry is an open conformance
gap; the PR that closes it removes the entry.
-/

#doc (Manual) "Divergences in which error a program reports" =>
%%%
tag := "divergences-errors"
%%%

In each program below the specification and the compiler both reject the
program, but the specification reports another class of error. Sometimes
both find the same errors and report a different one first. The issue
that each entry links will bring the specification in line with the
compiler.

# Names that are not declared

```
def main():
    var x: Nope = 1
    var u: Int = nope()
```

The compiler reports a type or a function that names no declaration as an
unknown declaration, `unknownVariable`. The specification reports
`invalidType` for the type and `unknownFunction` for the call
([#237](https://github.com/pmatos/mojo-grimoire/issues/237),
[#126](https://github.com/pmatos/mojo-grimoire/issues/126)). An origin
that names no declaration is `unknownVariable` in the compiler too, where
the specification reports `invalidOrigin`
([#440](https://github.com/pmatos/mojo-grimoire/issues/440)).

# Assignments to names that are not variables

```
@fieldwise_init
struct P(Movable):
    var x: Int

def main():
    P = 5
    Dict = 5
```

The compiler reports an assignment, without `var`, to a struct of the
program, to a subscript of a library function, or to a name of the
standard library such as `Dict` or `Optional`, as `immutablePlace`. The
specification reports `unknownVariable`
([#431](https://github.com/pmatos/mojo-grimoire/issues/431),
[#436](https://github.com/pmatos/mojo-grimoire/issues/436)).

# Empty literals and literals of no type

```
def f(b: Bool):
    print(b)

def main():
    f([])
    var t = True
    print(t == [[]])
```

The compiler reports an empty literal passed to a `Bool` parameter, or
compared with a `Bool`, as `typeMismatch`, and an empty literal inside a
literal compared with an array takes its type from the other operand. The
specification types the empty literal on its own, and reports
`invalidType` ([#299](https://github.com/pmatos/mojo-grimoire/issues/299),
[#300](https://github.com/pmatos/mojo-grimoire/issues/300),
[#285](https://github.com/pmatos/mojo-grimoire/issues/285)). `var u = []`
is "cannot emit an empty list without a contextual type" in the compiler,
and `invalidType` in the specification
([#128](https://github.com/pmatos/mojo-grimoire/issues/128)); `print([1, True])` is "could not infer type of parameter pack", and `typeMismatch`
in the specification ([#197](https://github.com/pmatos/mojo-grimoire/issues/197)).

# Literals that initialize a Bool, or an element of None

```
def g():
    pass

def main():
    var b = True
    print([2] == b)
    var xs = List[Int]([g()])
```

The compiler converts `[2]` to the other operand's type, a `Bool`, and
finds no initializer: `noMatchingInit`. It reports an element that is a
call returning nothing in a literal argument of `List[T](…)` the same way.
The specification reports `typeMismatch` for the first and `invalidType`
for the second ([#165](https://github.com/pmatos/mojo-grimoire/issues/165),
[#141](https://github.com/pmatos/mojo-grimoire/issues/141)).

# Literal operands of comparisons

```
def main():
    var t = True
    var ys: List[List[Int]] = [[1], [2]]
    var al: Array[List[Int], 2] = [[1], [2]]
    print(t or ([[2], ys[0]] == al))
```

The compiler converts a literal operand of a comparison to the other
operand's type, and that conversion decides which error comes first; here
it is the implicit copy of `ys[0]`. The specification reports
`typeMismatch` ([#338](https://github.com/pmatos/mojo-grimoire/issues/338)).
A left literal that holds an inner literal of the wrong length where an
`Int` is expected is `noMatchingInit` in the compiler, and `typeMismatch`
or `invalidType` in the specification
([#328](https://github.com/pmatos/mojo-grimoire/issues/328)).

# Operands that fit no operator

```
def main():
    var x = 1
    var s = S(1)        # S is a Movable struct with no methods
    var a = [2]
    print(x + s, a < x)
```

The compiler fails to convert the other operand, and reports
`typeMismatch`. The specification reports the struct, list or array
operand as an implicit copy first, `implicitCopy`
([#186](https://github.com/pmatos/mojo-grimoire/issues/186),
[#167](https://github.com/pmatos/mojo-grimoire/issues/167)). A condition
of `if` or `while` whose type has no `__bool__` is `missingMethod` in the
compiler, and `implicitCopy` or `typeMismatch` in the specification
([#195](https://github.com/pmatos/mojo-grimoire/issues/195)).

# Subscripts of a struct with a setter and no getter

```
@fieldwise_init
struct S(Copyable):
    var n: Int
    def __setitem__(mut self, i: Int, v: Int):
        self.n = v

@fieldwise_init
struct W(Copyable):
    var k: Int
    var s: S
    def __getitem__(self, i: Int) -> S:
        return self.s

def main():
    var w = W(1, S(2))
    w[0][0] = 5
```

The compiler reports a subscript of a struct that a getter returns, read
or assigned to, as `'S' has '__setitem__' but no '__getitem__' method`,
`missingMethod`. The specification reports `notAList`
([#198](https://github.com/pmatos/mojo-grimoire/issues/198),
[#310](https://github.com/pmatos/mojo-grimoire/issues/310)).

# Methods of lists

```
def main():
    var xs: List[Int]
    print(xs.pop(True))
    var ys: List[Int] = [1]
    var zs = ys.copy(1)
```

The compiler reports a misfit of a list method, `noMatchingMethod` or
`arityMismatch`, before an uninitialized receiver. The specification
reports the receiver first, `uninitializedUse`, and `copy(1)` as
`unknownAttribute`
([#412](https://github.com/pmatos/mojo-grimoire/issues/412),
[#197](https://github.com/pmatos/mojo-grimoire/issues/197)). The compiler
reports `copy()` of a list of elements that cannot be copied as
`violatedConstraint`, where the specification says `notCopyable`
([#428](https://github.com/pmatos/mojo-grimoire/issues/428)), and a field
named `copy` of a `Copyable` struct as `duplicate`, where the specification
says `missingMethod` ([#429](https://github.com/pmatos/mojo-grimoire/issues/429)).

# A list literal as an index

```
def main():
    var m = M(True)     # M is Movable
    var xs: List[Int] = [1, 2, 3]
    print(xs[[m]])
```

The compiler reports the misfit of the index first, `noMatchingMethod`;
the specification reports the copy of `m` first, `implicitCopy`
([#386](https://github.com/pmatos/mojo-grimoire/issues/386)).

# Transfers of an Int, and moves into a part of itself

```
def f(x: Int):
    var u = x^.nope
```

The compiler takes `x^` of an `Int` as the place `x`, and reports that
`Int` has no attribute `nope`, `unknownAttribute`; the specification
reports `transferFromBorrowed`
([#147](https://github.com/pmatos/mojo-grimoire/issues/147)). A value
moved into a place inside itself, `a.bs[0].a = a^`, is
`argumentExclusivity` in the compiler and `uninitializedUse` in the
specification ([#158](https://github.com/pmatos/mojo-grimoire/issues/158)).

# Returns

```
def g() -> Int:
    return

struct S:
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
        return n
```

The compiler converts what a `return` gives to the result's type, `None`
for a bare `return`, and to the struct's own type in `__init__`; both are
`typeMismatch`. The specification reports `invalidReturn`
([#446](https://github.com/pmatos/mojo-grimoire/issues/446),
[#437](https://github.com/pmatos/mojo-grimoire/issues/437)). A returned
reference whose origin argument is a temporary, as in `return pick(1)`,
is `escapingReference` in the compiler and `notAPlace` in the
specification ([#366](https://github.com/pmatos/mojo-grimoire/issues/366)).

# Types hidden by variables

```
def count(mut ys: List[Bool]) -> Int:
    return len(ys)

def main():
    var Bool = 1
    print(count(List[Bool]()))
```

The compiler reports the hidden type first, `valueAsType`; the
specification reports the temporary passed `mut`, `immutablePlace`
([#367](https://github.com/pmatos/mojo-grimoire/issues/367)).

# Self outside a method

```
struct T(Movable):
    var xs: List[Self]
```

The compiler resolves `Self` in a field's type, and reports this cycle as
`recursiveStruct`, and `Self` outside a struct with an error of its own.
The specification reports `invalidType`
([#203](https://github.com/pmatos/mojo-grimoire/issues/203)).

# Where declarations are resolved

```
def main():
    f(5, mk())
    print(zz)

def f(P: Int, q: P):
    pass
```

The compiler resolves a function's signature when a body first refers to
it, a struct's declaration when a signature names a list or an array of
it, and reports two methods of one signature with the struct's members,
after every free function's body. So its first error can be another one
than the specification's; here it is `valueAsType` at `f`'s signature,
where the specification reports `typeMismatch`
([#231](https://github.com/pmatos/mojo-grimoire/issues/231),
[#359](https://github.com/pmatos/mojo-grimoire/issues/359),
[#360](https://github.com/pmatos/mojo-grimoire/issues/360)).

# The arguments of range

```
def main():
    var a: Array[Int, 2] = [1, 2]
    var l = List[Int](range(a[5], [1, 2]))
```

The compiler reports the constant index out of range first; the
specification reports the literal of the wrong length first,
`noMatchingInit` ([#339](https://github.com/pmatos/mojo-grimoire/issues/339)).
