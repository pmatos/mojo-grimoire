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


def e(n: Int) -> Int:
    print("e", n)
    return n


def chg(mut t: T):
    t.n += 10
    print("chg", t.n)


def pick(c: Bool, ref a: T, ref b: T) -> ref[a, b] T:
    return a if c else b


def main():
    var a = T(1)
    var b = T(2)
    chg(pick(True, a, b))
    print("e", a.n, b.n)
