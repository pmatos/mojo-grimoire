trait A:
    def m(self, *, x: Int):
        ...


struct S(A):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def m(self, *, y: Int):
        print("y", y)


def g[T: A](t: T):
    t.m(x=5)


def main():
    var s = S(1)
    g(s)
