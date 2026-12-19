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
    var xs: List[T] = [T(1)]
    print("go")
    var ys: List[T] = [xs[0]]
    print("in", ys[0].n)
    print("after")
    print("then", xs[0].n)
    print("end")
