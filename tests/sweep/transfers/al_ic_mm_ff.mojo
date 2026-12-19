struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def h(mut a: T, mut b: T):
    print("in", a.n, b.n)
    a.n += 100
    b.n += 1000
    print("out", a.n, b.n)


def main():
    var p0 = P(T(1))
    var p1 = P(T(2))
    print("go")
    h(p0.t, p1.t)
    print("after")
    print("then", p0.t.n)
    print("end")
