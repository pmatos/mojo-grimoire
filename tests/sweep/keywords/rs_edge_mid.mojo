struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n * 10

    def __deinit__(deinit self):
        print("del", self.n)


def bad(n: Int) raises -> Int:
    print("raise", n)
    raise Error("x")


def f(a: T, var b: T, c: Int) raises:
    print("call", a.n, b.n, c)


def main():
    try:
        var o = T(9)
        var x = T(1)
        f(b=T(2), c=bad(3), a=T(4))
        print(o.n, x.n)
    except:
        print("h")
