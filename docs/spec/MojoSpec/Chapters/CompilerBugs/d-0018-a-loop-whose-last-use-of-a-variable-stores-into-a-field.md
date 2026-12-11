# A loop whose last use of a variable stores into a field (D-0018, provisional)

```
def f(var w: W):            # W holds two C, a and b; C prints its id when destroyed
    var i = 0
    while i < 2:
        w.a = C(10 + i)
        print("it", w.a.id)
        i += 1
    print("end")
```

Called with `W(C(1), C(2))`, the compiler destroys `w` whole at the end
of each iteration and again where the loop is left, and destroys the old
`w.a` again in the next iteration, so `w.b` is destroyed three times and
each new `w.a` twice. The same happens when the loop is left by
`return`. The specification destroys each value once, as it does when `w`
is used after the loop: an old `w.a` after its last use, and the rest of
`w` where the loop is left. It prints `drop 1`, `it 10`, `drop 10`,
`it 11`, `drop 11`, `drop 2`, `end`.

When `w` is used after the loop, but the loop's last use of `w.a` is a
store and `w.a` is stored again after the loop before any read, the
compiler destroys the value stored in the loop twice. The specification
destroys it once, when the store after the loop replaces it.
