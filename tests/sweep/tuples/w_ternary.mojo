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


def f(c: Bool):
    var x = T(1)
    var t = (T(2), T(3))
    print("s")
    var a, b = t if c else (x, x)
    print("e", a.n, b.n)


def main():
    f(True)
    f(False)
