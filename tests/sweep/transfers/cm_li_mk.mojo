struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        self.n = copy.n + 10
        print("copy", copy.n)

    def __init__(out self, *, deinit move: Self):
        self.n = move.n
        print("move", move.n)

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def mk() -> T:
    return T(5)


def main():
    print("go")
    var ys: List[T] = [mk()]
    print("in", ys[0].n)
    print("after")
    print("end")
