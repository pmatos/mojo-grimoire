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


def f(a: T, mut b: Int):
    print("call", a.n, b)
    b += 1


def main():
    var r = R(5)
    var x = T(1)
    f(b=r[e(3)], a=x)
    print("end")
