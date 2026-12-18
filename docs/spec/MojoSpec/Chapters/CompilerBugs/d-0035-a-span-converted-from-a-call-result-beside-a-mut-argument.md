# A span converted from a call result beside a `mut` argument (D-0035, provisional)

```
struct V(Movable):
    var t: String

    def __init__(out self, t: String):
        self.t = t

struct S(Movable):
    var v: V

    def __init__(out self):
        self.v = V(String(3))

    def wt(ref self) -> ref [self] String:
        return self.v.t

def main():
    var s = S()
    s.v.t += s.wt()
    print(s.v.t)
```

The right operand of a String `+=` is converted to a `StringSpan`. The
compiler does not check the String that `+=` changes against a span
converted from a call result whose origin strictly contains it, or from
a reference bound to one. Here the origin of `s.wt()` is all of `s`. The
compiler accepts the program and prints `33`, though `s.wt()` is `s.v.t`
itself. It rejects `s.v.t += s.v.t`, and a call `k(s.v.t, s.wt())` whose
second parameter is a plain `String`.

The specification reads the right operand of `+=` by origin. The origin
of `s.wt()` is `s`, which holds `s.v.t`, so the program is rejected
(`argumentExclusivity`), as `s.v.t += s.v.t` is.
