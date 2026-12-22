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


@fieldwise_init
struct P(Movable):
    var a: T
    var b: T


def main():
    var x = T(1)
    var p = P(x, x)
    print(p.a.n, p.b.n)
