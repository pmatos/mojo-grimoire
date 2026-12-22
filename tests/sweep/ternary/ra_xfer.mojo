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


def vt(var a: T, b: T):
    print("vt", a.n, b.n)


def boom(n: Int) raises -> Int:
    print("boom", n)
    if n > 1:
        raise Error("b")
    return n


def f(c: Bool) raises:
    var x = T(1)
    var y = T(2)
    try:
        vt(x^ if c else y^, T(boom(2)))
    except:
        print("caught")
    print("e")


def main() raises:
    f(True)
    print("--")
    f(False)
