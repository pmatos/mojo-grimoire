trait A:
    def m(self, x: Int):
        ...


struct S(A):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def m(self, *, x: Int):
        print("x", x)


def main():
    var s = S(1)
    s.m(x=1)
