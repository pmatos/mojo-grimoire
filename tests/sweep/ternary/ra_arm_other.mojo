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


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def ti(t: T, n: Int):
    print("ti", t.n, n)


def boom(n: Int) raises -> Int:
    print("boom", n)
    if n > 1:
        raise Error("b")
    return n


def f(c: Bool) raises:
    var x = T(1)
    try:
        ti(mk(5), boom(2) if c else boom(1))
    except:
        print("caught")
    print("e", x.n)


def main() raises:
    f(True)
    print("--")
    f(False)
