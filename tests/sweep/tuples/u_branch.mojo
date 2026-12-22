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
    var a, b = (T(1), T(2))
    if c:
        print("then", a.n)
    else:
        print("else", b.n)
    print("out")


def main():
    f(True)
    f(False)
