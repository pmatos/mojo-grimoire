struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


@fieldwise_init
struct S(Movable):
    var a: T
    var b: T


def main():
    var s = S(T(1), T(2))
    print("s")
    var a, b = (s.a, s.b)
    print("e", a.n, b.n)
