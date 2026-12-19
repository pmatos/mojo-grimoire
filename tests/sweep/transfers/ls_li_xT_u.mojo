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
    var x = T(1)
    print("go")
    var ys: List[T] = [x^]
    print("in", ys[0].n)
    print("after")
    print("then", x.n)
    print("end")
