struct T(ImplicitlyCopyable):
    var n: Int
    var l: String

    def __init__(out self, n: Int):
        self.n = n
        self.l = String(n)

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def fv(var a: T):
    print("in", a.n)


def main():
    var x = T(1)
    print("go")
    fv(x^)
    print("after")
    print("then", x.n)
    print("end")
