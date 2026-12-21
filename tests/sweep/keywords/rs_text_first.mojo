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


def f(a: T, b: Int):
    print("call")


def main():
    try:
        f(b=bad(1), a=T(5))
    except:
        print("h")
