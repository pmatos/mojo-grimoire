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


def use(t: T):
    print("use", t.n)


def apa[F: def()](f: F, t: T):
    f()
    print("apa", t.n)


def main():
    var x = T(1)
    def f() {mut x}:
        use(x)
    apa(f, x)
