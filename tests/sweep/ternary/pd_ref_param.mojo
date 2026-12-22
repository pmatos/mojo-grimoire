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


def chg(mut t: T):
    t.n += 10
    print("chg", t.n)


def go(c: Bool, ref a: T, ref b: T):
    use(a if c else b)
    chg(a if c else b)


def main():
    var a = T(1)
    var b = T(2)
    go(True, a, b)
    print(a.n, b.n)
