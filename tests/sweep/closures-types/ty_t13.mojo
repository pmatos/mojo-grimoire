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


def ap[F: def(mut T)](f: F):
    var t = T(1)
    f(t)
    print(t.n)


def main():
    var x = 1
    def g(mut b: T) {imm}:
        b.n = x
    ap(g)
