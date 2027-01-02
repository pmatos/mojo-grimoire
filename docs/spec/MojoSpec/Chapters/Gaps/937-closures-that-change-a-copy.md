# Closures that change what they hold, and other closures

```
def main():
    var a = [1, 2, 3]
    var s = Span(a)
    def f() {var s}:    # outside the subset
        print(len(s))
    f()
```

A closure may change what it holds by `var`. The specification says that such a change lasts to the next call
only when the closure is held in memory, as Mojo does without optimization. With it, Mojo may lose a change of a
closure in memory, or read a value that has been destroyed.

The specification defines functions inside functions, closures and `lambda`.
It marks a program that holds one of these as outside the subset
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)):

- A closure that captures the variable of an `except` by `var`.
- A closure whose result is a reference to a variable of a type that is used by
  value, such as an `Int`, captured by `mut` or `ref`.
- A function with default values used as a value of a function type.
- A closure that captures by `var` a `Span` or a pointer, though not a `StringSpan`.
- A `lambda` with parameters in brackets whose result has a type that names one of these, when `->` does not say so.

It marks a function type as outside the subset when an origin in its brackets is not the only parameter there, or
stands after an origin with no name
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)): `def[o: Origin, n: Int](Pointer[Int, o]) -> Int`.

It rejects some programs that Mojo accepts: a variable or a result whose type is a function type with a `where` that does not
hold, where nothing calls the value ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)); `s[3]` where the method
`__getitem__` has a parameter whose default value is a `lambda`; `map` over a closure that refers to a variable; and a function with a
`where` and no parameters in brackets, given where `F: def(Int) -> Int` bounds the type of the argument
([#2504](https://github.com/pmatos/mojo-grimoire/issues/2504)).

One more thing differs: when `var g = f` is the last use of a closure `f`, or a
closure is put in a tuple or an `Optional`, Mojo does not run the move
initializers of what the closure holds as often as the specification says.
