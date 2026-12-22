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


struct P:
    var t: T
    var u: T
    def __init__(out self):
        self.t = T(1)
        self.u = T(2)
    def go(self):
        def f() {imm self}:
            use(self.t)
        f()


def main():
    var p = P()
    p.go()
    var t = p.t
    def f() {imm p}:
        use(p.t)
    f()
