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


def idr(ref a: T) -> ref[a] T:
    return a


def fv(var a: T):
    print("in", a.n)


def main():
    var x = T(1)
    print("go")
    fv(idr(x))
    print("after")
    print("end")
