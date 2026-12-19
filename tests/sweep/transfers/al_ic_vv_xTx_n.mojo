struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


@fieldwise_init
struct Q(Movable):
    var t: T
    var u: T


def h(var a: T, var b: T):
    print("in", a.n, b.n)
    a.n += 100
    b.n += 1000
    print("out", a.n, b.n)


def main():
    var x = T(1)
    print("go")
    h(x^, x)
    print("after")
    print("end")
