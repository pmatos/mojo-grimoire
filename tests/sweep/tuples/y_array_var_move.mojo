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
    var xs = [(T(1), T(2)), (T(3), T(4))]
    print("s")
    for var a, b in xs^:
        print("a", a.n)
        print("b", b.n)
        print("x")
    print("e")
