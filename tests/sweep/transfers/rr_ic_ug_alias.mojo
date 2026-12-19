struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def main():
    var xs: List[Int] = [0, 1, 0]
    print("go")
    xs.unsafe_get(xs[1]) = 5
    print("after")
    print("then", xs[1])
    print("end")
