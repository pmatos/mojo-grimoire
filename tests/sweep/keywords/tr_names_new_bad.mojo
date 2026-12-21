trait A:
    def m(self, x: Int):
        ...


struct S(A):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def m(self, q: Int):
        print("q", q)


def g[T: A](t: T):
    t.m(q=1)


def main():
    var s = S(1)
    g(s)
