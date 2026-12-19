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


def h(mut a: T, b: T):
    print("in", a.n, b.n)
    a.n += 100
    print("out", a.n, b.n)


def main():
    var x = T(1)
    print("go")
    h(x, idr(x))
    print("after")
    print("then", x.n)
    print("end")
