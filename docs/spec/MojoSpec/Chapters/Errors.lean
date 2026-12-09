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
    var u: Int = nope()
```

The compiler reports a function that names no declaration as an unknown
declaration, `unknownVariable`. The specification reports `unknownFunction`
for the call ([#126](https://github.com/pmatos/mojo-grimoire/issues/126)). An origin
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
```

The compiler reports an assignment, without `var`, to a struct of the
program or to a subscript of a library function as `immutablePlace`. The
specification reports `unknownVariable`
([#431](https://github.com/pmatos/mojo-grimoire/issues/431)).

For `String = 5`, the compiler reports `immutablePlace`, while the
specification reports `unknownVariable`
([#445](https://github.com/pmatos/mojo-grimoire/issues/445)).

# Empty literals and literals of no type

```
def main():
    var u = []
```

`var u = []` is
"cannot emit an empty list without a contextual type" in the compiler, and
`invalidType` in the specification
([#128](https://github.com/pmatos/mojo-grimoire/issues/128)); `print([1,
True])` is "could not infer type of parameter pack", and `typeMismatch` in
the specification ([#197](https://github.com/pmatos/mojo-grimoire/issues/197)).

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
[#141](https://github.com/pmatos/mojo-grimoire/issues/141)). A literal on
the left of a comparison with a `Bool` that starts with an integer
literal and holds an empty literal, `print([1, []] == b)`, is
`noMatchingInit` in the compiler and `invalidType` in the specification
([#165](https://github.com/pmatos/mojo-grimoire/issues/165)).

# Literal operands of comparisons

```
def ga() -> Array[Int, 2]:
    return [1, 2]

def main():
    var x = 1
    print([[x, 0, x], [1, 1]] >= ga())
```

The compiler converts a literal operand of a comparison to the other
operand's type. A left literal that holds an inner literal of the wrong
length where an `Int` is expected fails SIMD's constraint there:
`noMatchingInit`. The specification reports `typeMismatch`, or
`invalidType` for an inner literal of empty literals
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

# A repeated fieldwise initializer and a cycle

```
@fieldwise_init
struct R(Movable):
    var a: Array[R, 2]
    def __init__(out self, var a: Array[R, 2]):
        self.a = a^

def main():
    pass
```

The compiler resolves the structs that a declaration's list and array
fields reach, and rejects a cycle of arrays there, before it reports an
initializer that repeats the one `@fieldwise_init` synthesizes. Here it
reports `recursiveStruct`, and the specification `duplicate`
([#757](https://github.com/pmatos/mojo-grimoire/issues/757)).

# An origin before a later struct's field types

```
def f(r: R, x: Int) -> ref [x] Int:
    return x

@fieldwise_init
struct R(Movable):
    var y: Nope

def main():
    pass
```

The compiler reports the `read` $`\mathsf{Int}` in the origin,
`escapingReference`, before the unknown type of a field of a struct that
the signature names and that is declared after it. The specification
reports `unknownVariable` at the struct
([#225](https://github.com/pmatos/mojo-grimoire/issues/225)).

# A struct that an earlier body constructs

```
def f():
    var r = R(1)
    print(nope)

@fieldwise_init
struct R(Movable):
    var x: Int
    var y: Nope

def main():
    pass
```

The compiler resolves the declaration of a struct where a body checked
before it first refers to it, and reports the unknown type of its field,
`unknownVariable` at the struct, before the rest of that body. The
specification resolves it at its place, and reports the construction
first, `noMatchingInit`
([#790](https://github.com/pmatos/mojo-grimoire/issues/790)).
