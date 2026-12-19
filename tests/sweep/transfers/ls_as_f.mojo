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


def main():
    var p0 = P(T(1))
    var y = T(9)
    print("go")
    y = p0.t
    print("in", y.n)
    print("after")
    print("end")
