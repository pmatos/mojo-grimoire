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
    var xs: List[T] = [T(1), T(2)]
    print("go")
    h(xs[0], xs[0])
    print("after")
    print("then", xs[0].n)
    print("end")
