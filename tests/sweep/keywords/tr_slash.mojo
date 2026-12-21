trait A:
    def m(self, x: Int, /):
        ...


struct S(A):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def m(self, x: Int):
        print("x", x)


def g[T: A](t: T):
    t.m(5)


def main():
    var s = S(1)
    g(s)
    s.m(x=1)
