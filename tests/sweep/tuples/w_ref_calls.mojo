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


def g(ref t: T) -> ref[t] T:
    return t


def main():
    var x = T(1)
    print("s")
    var a, b = (g(x), g(x))
    print("e", a.n, b.n)
