struct T(Deinitable, ImplicitlyCopyable, Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)


def f[A: ImplicitlyCopyable & Movable & Deinitable](x: A):
    var y = x
    print("end")


def main():
    f(T(1))
