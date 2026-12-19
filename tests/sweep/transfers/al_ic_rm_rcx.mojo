struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def idr(ref a: T) -> ref[a] T:
    return a


def h(a: T, mut b: T):
    print("in", a.n, b.n)
    b.n += 1000
    print("out", a.n, b.n)


def main():
    var x = T(1)
    print("go")
    h(idr(x), x)
    print("after")
    print("then", x.n)
    print("end")
