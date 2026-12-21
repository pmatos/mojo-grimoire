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


struct R:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, k: Int) -> Int:
        print("get", self.n, k)
        return self.n * 10 + k

    def __setitem__(mut self, k: Int, v: Int):
        print("set", self.n, k, v)


def e(n: Int) -> Int:
    print("e", n)
    return n


struct C:
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        print("conv", n)
        self.n = n

    def __deinit__(deinit self):
        print("delC", self.n)


def f(a: C, var b: T, c: C):
    print("call", a.n, b.n, c.n)


def main():
    var x = T(1)
    var r = R(5)
    f(c=r[3], b=x, a=e(2))
    print(x.n)
