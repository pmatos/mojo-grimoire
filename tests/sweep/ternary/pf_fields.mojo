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


def e(n: Int) -> Int:
    print("e", n)
    return n


def chg(mut t: T):
    t.n += 10
    print("chg", t.n)


@fieldwise_init
struct P(Movable):
    var a: T
    var b: T


def f(c: Bool):
    var p = P(T(1), T(2))
    print("s")
    chg(p.a if c else p.b)
    print("e", p.a.n, p.b.n)


def main():
    f(True)
    print("--")
    f(False)
