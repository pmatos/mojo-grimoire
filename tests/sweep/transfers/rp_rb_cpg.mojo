struct T(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def cpg[U: Copyable](a: U) -> U:
    return a.copy()


def main():
    var x = T(1)
    print("go")
    ref y = cpg(x)
    print("in", y.n)
    print("after")
    print("then", x.n)
    print("end")
