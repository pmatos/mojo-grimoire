# Closures that change what they hold, and other closures

```
def main():
    var x = 1
    def f() {var x}:
        x += 1    # changes the copy that the closure holds
        print(x)
    f()
```

The specification defines functions inside functions, closures and `lambda`.
It marks a program that holds one of these as outside the subset
([#937](https://github.com/pmatos/mojo-grimoire/issues/937)):

- A closure whose body changes a variable that it captures by `var`, itself or
  through another closure that captures it by `mut`. Mojo accepts it, but a
  second call may then read a value that has been destroyed.
- A closure that captures the variable of an `except` by `var`.
- A closure whose result is a reference to a variable of a type that is used by
  value, such as an `Int`, captured by `mut` or `ref`.
- A function with default values used as a value of a function type.

Two things differ:

- Where a closure captures `x` by `imm` and also captures a closure that changes
  `x`, its body may not change `x` in Mojo. The specification lets it.
- When `var g = f` is the last use of a closure `f`, or a closure is put in a list
  or a tuple, Mojo runs the move initializers of what the closure holds fewer
  times than the specification says.
