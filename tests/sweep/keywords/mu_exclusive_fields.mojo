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


struct P:
    var a: T
    var b: T

    def __init__(out self):
        self.a = T(1)
        self.b = T(2)


def f(mut x: T, mut y: T):
    x.n = 5
    print("call", x.n, y.n)


def main():
    var p = P()
    f(y=p.a, x=p.b)
    print(p.a.n, p.b.n)
