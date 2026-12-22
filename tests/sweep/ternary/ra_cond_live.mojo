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


def use(t: T):
    print("use", t.n)


def rc(b: Bool) raises -> Bool:
    print("rc", b)
    if b:
        raise Error("rc")
    return b


def f(c: Bool) raises:
    var x = T(1)
    var y = T(2)
    try:
        use(x if rc(c) else y)
    except:
        print("caught", x.n)
    print("e")


def main() raises:
    f(True)
    print("--")
    f(False)
