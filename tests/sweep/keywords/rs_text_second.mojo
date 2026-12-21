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


def f(a: Int, b: T, c: T):
    print("call")


def main():
    try:
        f(c=T(5), b=T(6), a=bad(1))
    except:
        print("h")
