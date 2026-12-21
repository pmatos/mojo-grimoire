struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n * 10

    def __deinit__(deinit self):
        print("del", self.n)


def f(a: T = T(7), b: T = T(8), c: T = T(9)):
    print("call", a.n, b.n, c.n)


def main():
    f(b=T(1))
    print("end")
