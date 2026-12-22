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


def ap[F: def() raises](f: F) raises:
    f()


def main() raises:
    var x = T(1)
    def g() {imm}:
        print("g", x.n)
    ap(g)
    print("end")
