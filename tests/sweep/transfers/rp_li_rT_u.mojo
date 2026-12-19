struct T(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def main():
    var x = T(1)
    ref r = x
    print("go")
    var ys: List[T] = [r^]
    print("in", ys[0].n)
    print("after")
    print("then", x.n)
    print("end")
