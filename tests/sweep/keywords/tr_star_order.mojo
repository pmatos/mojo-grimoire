trait A:
    def m(self, *, x: Int, y: Int):
        ...


struct S(A):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def m(self, *, y: Int, x: Int):
        print("x", x, "y", y)


def g[T: A](t: T):
    t.m(x=5, y=6)


def main():
    var s = S(1)
    g(s)
