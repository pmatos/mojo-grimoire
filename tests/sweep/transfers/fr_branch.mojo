struct V(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __init__(out self, *, deinit move: Self):
        print("move", move.n)
        self.n = move.n + 10

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var a: V


def mk(n: Int) -> V:
    return V(n)


def take(var t: V):
    print("take", t.n)


def f(c: Bool):
    var p = P(V(1))
    print("s")
    if c:
        take(p.a)
    p.a = mk(3)
    print("e", p.a.n)


def main():
    f(True)
    print("--")
    f(False)
