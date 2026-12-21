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


def main():
    var a = T(1)
    var b = T(2)
    var t = (T(3), T(4))
    print("s", a.n, b.n)
    a, b = t
    print("e", t[0].n, a.n, b.n)
