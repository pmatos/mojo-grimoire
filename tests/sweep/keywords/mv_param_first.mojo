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


def g(x: T) -> Int:
    return x.n


def f(var a: T, b: Int):
    print("call", a.n, b)


def main():
    var x = T(1)
    f(b=g(x), a=x^)
