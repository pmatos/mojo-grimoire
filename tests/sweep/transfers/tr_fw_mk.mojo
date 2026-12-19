struct T(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


@fieldwise_init
struct P(Movable):
    var t: T


def mk() -> T:
    return T(5)


def main():
    print("go")
    var q = P(mk())
    print("in", q.t.n)
    print("after")
    print("end")
