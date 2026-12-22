struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def use(t: T):
    print("use", t.n)


struct S[F: def() & Movable]:
    var f: Self.F
    def __init__(out self, var f: Self.F):
        self.f = f^


def main():
    var x = T(1)
    def g() {var x}:
        use(x)
    var s = S(g^)
    print("s")
    s.f()
    print("end")
