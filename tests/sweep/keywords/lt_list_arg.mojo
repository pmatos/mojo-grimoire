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


def f(a: List[T], b: Int):
    print("call", a[0].n, b)


def main():
    var x = T(1)
    var r = R(5)
    f(b=r[2], a=[x, T(3)])
    print(x.n)
