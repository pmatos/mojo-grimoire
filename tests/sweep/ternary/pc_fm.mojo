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


def chg(mut t: T):
    t.n += 10
    print("chg", t.n)


@fieldwise_init
struct P(Movable):
    var a: T
    var b: T


def f(c: Bool, mut mx: T, mut my: T):
    var x = T(1)
    var y = T(2)
    var p = P(T(3), T(4))
    print("s")
    chg(p.a if c else my)
    print(x.n, y.n)
    print(p.a.n, p.b.n)


def main():
    var mx = T(23)
    var my = T(24)
    f(True, mx, my)
    print("--")
    f(False, mx, my)
