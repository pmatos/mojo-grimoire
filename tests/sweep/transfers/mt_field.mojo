struct T(ImplicitlyCopyable, Writable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)

    def write_to(self, mut w: Some[Writer]):
        w.write("T", self.n)


def two(var a: T, var b: T):
    print("two", a.n, b.n)


@fieldwise_init
struct P(Movable):
    var a: T
    var b: T


def main():
    var p = P(T(1), T(2))
    two(p.a, p.a)
    print("end")
