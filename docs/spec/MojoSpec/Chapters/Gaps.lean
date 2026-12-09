import VersoManual

open Verso.Genre Manual

/-!
The known gaps of Appendix A: the parts of Mojo that the specification does
not define yet (`docs/decisions/spec.md#appendix-a`). A PR that covers a gap
removes its entry; a PR that finds one adds it.
-/

#doc (Manual) "Known gaps" =>
%%%
tag := "known-gaps"
%%%

A known gap is a part of Mojo that this specification does not define yet.
Mojo programs that use one are outside the subset that the specification
covers. Some of them the specification marks as outside the subset (the
section "What the subset leaves out"); others it rejects with an error
class, although the compiler accepts them. Each gap below is tracked by an
issue of mojo-grimoire, which the entry links.

# Whole parts of the language

These parts of Mojo have no syntax in the specification at all. A program
that uses one is a syntax error here.

- Numeric types other than `Int` and `Bool`: `Float64` and the other
  floating-point types, `UInt` and the sized integers, and `SIMD` vectors.
- The operators `/`, `**`, `&`, `|`, `^`, `~`, `<<`, `>>`, `is` and `in`.
- Strings as values: the type `String`, string literals anywhere but as
  arguments of `print`, and string methods
  ([#238](https://github.com/pmatos/mojo-grimoire/issues/238),
  [#243](https://github.com/pmatos/mojo-grimoire/issues/243)).
- Tuples, `Optional`, `Dict`, `Set`, `Span`, pointers and the rest of the
  standard library's types, and the methods of `List` other than `append`,
  `pop` and `copy`
  ([#427](https://github.com/pmatos/mojo-grimoire/issues/427),
  [#445](https://github.com/pmatos/mojo-grimoire/issues/445)).
- `for` loops, `break` and `continue`
  ([#276](https://github.com/pmatos/mojo-grimoire/issues/276)), and the
  statements `with`, `match`, `del` and `assert`.
- Errors: `raises`, `raise`, `try`, `except` and `finally`.
- Traits as declarations, parametric functions and structs (`[T: Trait]`),
  compile-time parameters, `comptime` and `@parameter`. A struct's
  conformances are read only for its copying mode.
- Functions as values, closures and nested functions
  ([#418](https://github.com/pmatos/mojo-grimoire/issues/418)), and
  overloaded initializers, operators and the other methods that the
  language calls by a construct of its own
  ([#417](https://github.com/pmatos/mojo-grimoire/issues/417)).
- Keyword arguments and default values of parameters
  ([#352](https://github.com/pmatos/mojo-grimoire/issues/352)), and
  variadic parameters.
- Modules and packages: `import` and `from … import`.

# Constructs outside the subset

The specification recognizes these constructs and marks a program that
holds one as outside the subset, without rejecting it.

```
def main():
    var r = range(3)        # range outside List[T](…)
    var s = "hello"         # a string literal outside print
    var i = 0
    while True:
        if i > 2:
            break           # break and continue
        i += 1
```

- A string literal anywhere but as an argument of `print`
  ([#238](https://github.com/pmatos/mojo-grimoire/issues/238)).
- A call of `range` anywhere but as the one argument of `List[T](…)`
  ([#239](https://github.com/pmatos/mojo-grimoire/issues/239)).
- `break` and `continue`
  ([#276](https://github.com/pmatos/mojo-grimoire/issues/276)).
- A function used as a value
  ([#418](https://github.com/pmatos/mojo-grimoire/issues/418)).
- Overloads of `print`, `len` or `range`, of an initializer, or of a
  method that an operator, a subscript, a test, a call of a value or a
  copy calls, and overloads that a call names ambiguously, which Mojo
  rejects as "ambiguous call to 'f'"
  ([#417](https://github.com/pmatos/mojo-grimoire/issues/417)). Overloads
  of a free function, and of a method called by its name, are not
  outside the subset. Nor is one `__init__` of a `@fieldwise_init` struct
  beside the initializer it synthesizes: the `__init__` the program
  declares stands alone, so a construction that only the synthesized
  one fits is rejected, where the compiler runs it.

# Constructs the specification rejects

The compiler accepts each program below, and the specification rejects it,
because it does not define the construct yet.

## Methods that traits supply

```
struct T(Sized, Movable):
    var a: Int
    def __init__(out self):
        self.a = 2
    def __len__(self) -> Int:
        return self.a

def main():
    var t = T()
    print(len(t))
```

The compiler calls `__len__` and prints `2`; the specification rejects the
program with `noMatchingInit`, since it does not read the conformance to
`Sized` ([#230](https://github.com/pmatos/mojo-grimoire/issues/230)). The
same holds for the comparison methods that `Equatable` and `Comparable`
supply ([#194](https://github.com/pmatos/mojo-grimoire/issues/194)), and
for the rules that `TrivialRegisterPassable` sets on a declaration: the
compiler rejects such a struct with a field of a type that is not itself
`TrivialRegisterPassable`, or with a `__deinit__`, and the specification
accepts both ([#217](https://github.com/pmatos/mojo-grimoire/issues/217)).
Such a struct is used by value, as an `Int` is: a transfer `p^` of it has
no effect, and it is copied when it is passed `read`. A
conformance to a trait that does not exist is accepted, where the compiler
reports `unknownVariable`
([#435](https://github.com/pmatos/mojo-grimoire/issues/435)).

## A hand-written copy initializer

With `Res` a `Movable` struct with one field `id`:

```
@fieldwise_init
struct S(Copyable):
    var r: Res
    def __init__(out self, *, copy: Self):
        print("copying")
        self.r = Res(copy.r.id)
```

The compiler calls the initializer for `s.copy()`, and prints `copying`.
The specification does not define a keyword-only parameter
([#184](https://github.com/pmatos/mojo-grimoire/issues/184)). A
`__copyinit__` or `__moveinit__` whose `self` is declared `out self: Self`
is rejected with `unknownAttribute` where the compiler reports
`uninitializedUse`, since the specification gives every `out` method's
`self` the type `None` ([#639](https://github.com/pmatos/mojo-grimoire/issues/639)).

## An `out` parameter outside the subset

An `out` parameter of a free function is the call's result. Two shapes of
it remain outside the subset, one reports a different class, and a result
built field by field is checked as the compiler checks it. A generic function with one, such as
`def pick[T: Copyable](out r: T): pass`, is a parametric function, which
the subset leaves out above: the compiler reads the declaration and
reports the unset result, and the specification reports a syntax error at
the declaration. A `main` that declares one, or any other shape of `main`
than no parameters and no result, is `noMain` in the specification, where
the compiler reports that `main()` does not return a value or does not
accept arguments ([#668](https://github.com/pmatos/mojo-grimoire/issues/668)).
A free function whose `out` parameter is named `self` is outside the
subset too: the compiler reads it as an `out` parameter named `self`,
accepts `def f(out self: Int): self = 1`, and reports `use of
uninitialized value 'self'` for one left unset, while the specification
reports `outside the subset` at the declaration. A result the body builds
field by field is rejected as the compiler rejects it: `'r'` used with all
fields manually initialized, without calling an `__init__` method, when
every field is assigned (`uninitializedUse`), and `'r.f'` uninitialized at
the return when a field is not (`uninitializedAtExit`).

## None as a value

```
def main():
    var u = None
```

The compiler accepts `None` written as an expression, and as the type of a
parameter or of a field. The specification accepts `None` only as the value
of a call that returns nothing
([#183](https://github.com/pmatos/mojo-grimoire/issues/183)).

## Operators on lists

```
def main():
    var xs: List[Int] = [5, 6]
    xs *= 2
    print(len(xs))
```

The compiler repeats and concatenates lists with `*` and `+`; the
specification has neither
([#188](https://github.com/pmatos/mojo-grimoire/issues/188)).

## Fields and methods of values that are not places

With `T` a struct with a field `n` and a method `__neg__(self) -> Self`:

```
def main():
    var t = T(1)
    print((-t).n)
```

The compiler reads a field or an element, or calls a method, of any value,
such as the result of an operator or of a call that returns a value. The
specification reads them only on a place or on a call that returns a reference
([#206](https://github.com/pmatos/mojo-grimoire/issues/206)), and only a
place through a struct's subscript getter and setter as far as the section
on subscripts says ([#198](https://github.com/pmatos/mojo-grimoire/issues/198)).

## References bound to values and to moved places

```
def mk() -> List[Int]:
    return [1, 2]

def main():
    ref r = mk()
    r.append(3)
    print(r)
```

The compiler binds `ref r = e` to a temporary when `e` is a value, to `a`
for `ref r = a^`, and to a place whose value was moved away; the
specification binds a reference only to an initialized place or to a call
that returns a reference
([#124](https://github.com/pmatos/mojo-grimoire/issues/124),
[#102](https://github.com/pmatos/mojo-grimoire/issues/102),
[#132](https://github.com/pmatos/mojo-grimoire/issues/132)).

## Names the compiler reads in context

```
def main():
    var mut = 3
    _: Int = 4
    print(mut)
```

The compiler reads `mut`, `out`, `deinit` and `raises` as names outside a
convention, and accepts an annotated discard `_: T = e`; the specification
reserves the four words and has no annotated discard
([#78](https://github.com/pmatos/mojo-grimoire/issues/78),
[#401](https://github.com/pmatos/mojo-grimoire/issues/401)). It reads `_`
as a variable, where the compiler reads it as a discard pattern
([#399](https://github.com/pmatos/mojo-grimoire/issues/399)), and it
always reads `Int`, `Bool`, `None`, `List` and `Array` as the builtin
types, even when the program declares a struct of that name
([#452](https://github.com/pmatos/mojo-grimoire/issues/452)).
