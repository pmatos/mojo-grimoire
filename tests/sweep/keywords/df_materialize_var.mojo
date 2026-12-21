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


def e(n: Int) -> Int:
    print("e", n)
    return n


def f(var a: T = T(7), var b: T = T(8), c: Int = 3):
    print("call", a.n, b.n, c)


def main():
    var x = T(1)
    f(c=e(4), b=x)
    print("end")
