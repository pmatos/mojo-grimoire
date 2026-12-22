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


def take(var t: T):
    print("take", t.n)


def f(c: Bool, a: T, mut b: T):
    use(a if c else b)
    take(a if c else b)


def main():
    var a = T(1)
    var b = T(2)
    f(True, a, b)
    f(False, a, b)
