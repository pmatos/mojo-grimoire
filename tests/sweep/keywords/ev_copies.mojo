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


def f(var a: T, var b: T, var c: T):
    print("call", a.n, b.n, c.n)


def main():
    var x = T(1)
    var y = T(2)
    var z = T(3)
    f(c=z, a=x, b=y)
    print(x.n, y.n, z.n)
