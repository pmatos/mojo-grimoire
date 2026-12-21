struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def m(self, /, *, a: Int):
        print(self.n, a)


def main():
    var s = S(1)
    s.m(a=2)
    S.m(s, a=2)
