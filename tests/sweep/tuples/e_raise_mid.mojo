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


def fail(n: Int) raises -> T:
    print("fail", n)
    raise Error("no")


def g() raises:
    var t = (T(1), fail(2))
    print("in", t[0].n)


def main():
    try:
        g()
    except e:
        print("caught", e)
