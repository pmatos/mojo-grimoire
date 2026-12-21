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


struct C:
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        print("conv", n)
        self.n = n

    def __deinit__(deinit self):
        print("delC", self.n)


def f(var a: C, c: C, t: T):
    print("call", a.n, c.n)


def main():
    f(t=T(4), c=3, a=2)
