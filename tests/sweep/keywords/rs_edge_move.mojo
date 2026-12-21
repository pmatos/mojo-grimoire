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


def f(var a: T, c: Int) raises:
    print("call", a.n, c)


def main():
    var x = T(1)
    try:
        f(a=x^, c=bad(3))
    except:
        print("h", x.n)
