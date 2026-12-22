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
    var t = (T(1), T(2))
    ref a, b = t
    print(a.n, b.n)
    t[0] = T(3)
    print("x", a.n)
    print(b.n)
    print("y", t[0].n)
