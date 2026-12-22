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


@fieldwise_init
struct Hold[F: def() & Movable & ImplicitlyCopyable]:
    var f: Self.F

    def go(self):
        self.f()


def main():
    var x = T(1)
    def f() {imm x}:
        use(x)
    var s = Hold(f)
    print("s")
    s.f()
    s.go()
    print("end")
