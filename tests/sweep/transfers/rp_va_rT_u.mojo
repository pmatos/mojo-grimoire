struct T(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def fv(var a: T):
    print("in", a.n)


def main():
    var x = T(1)
    ref r = x
    print("go")
    fv(r^)
    print("after")
    print("then", x.n)
    print("end")
