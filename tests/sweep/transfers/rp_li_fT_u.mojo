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
    var p0 = P(T(1))
    print("go")
    var ys: List[T] = [p0.t^]
    print("in", ys[0].n)
    print("after")
    print("then", p0.t.n)
    print("end")
