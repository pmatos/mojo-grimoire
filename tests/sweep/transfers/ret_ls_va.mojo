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


def g(var a: T) -> T:
    return a


def main():
    var x = T(1)
    print("go")
    var y = g(x^)
    print("in", y.n)
    print("after")
    print("end")
