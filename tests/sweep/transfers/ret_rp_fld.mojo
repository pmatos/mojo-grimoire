struct T(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def g(p: P) -> T:
    return p.t


def main():
    var p0 = P(T(2))
    print("go")
    var y = g(p0)
    print("in", y.n)
    print("after")
    print("then", p0.t.n)
    print("end")
