struct S(Copyable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v


struct N:
    var v: Int

    def __init__(out self, v: Int):
        self.v = v


struct A(ImplicitlyCopyable):
    var s: S

    def __init__(out self, v: Int):
        self.s = S(v)

    def __init__(out self, *, copy: Self):
        self.s = S(copy.s.v + 1)


struct B(Copyable):
    var n: N

    def __init__(out self, v: Int):
        self.n = N(v)

    def __init__(out self, *, copy: Self):
        self.n = N(copy.n.v + 10)


def main():
    var a = A(1)
    var b = a
    print(a.s.v, b.s.v)
    var c = B(1)
    var d = c.copy()
    print(c.n.v, d.n.v)
