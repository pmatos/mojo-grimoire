struct T(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


@fieldwise_init
struct P(Movable):
    var t: T


def mk() -> T:
    return T(5)


def fr(a: T):
    print("in", a.n)


def main():
    print("go")
    fr(mk())
    print("after")
    print("end")
