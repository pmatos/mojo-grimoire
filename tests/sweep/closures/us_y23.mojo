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
struct P:
    var t: T
    var u: T


def main():
    var p = P(T(1), T(2))
    def f() {imm p}:
        use(p.t)
    f()
    print("end")
