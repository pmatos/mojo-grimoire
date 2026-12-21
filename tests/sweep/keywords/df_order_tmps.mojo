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


def f(a: T, b: T = T(8), c: T = T(9)):
    print("call", a.n, b.n, c.n)


def main():
    f(c=T(1), a=T(2))
    print("end")
