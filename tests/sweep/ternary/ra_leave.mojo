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


def boom(n: Int) raises -> Int:
    print("boom", n)
    if n > 1:
        raise Error("b")
    return n


def g(c: Bool) raises:
    var x = T(1)
    var y = T(2)
    print("k", boom(2) if c else x.n)
    print("g", y.n)


def f(c: Bool):
    try:
        g(c)
    except:
        print("caught")


def main():
    f(True)
    print("--")
    f(False)
