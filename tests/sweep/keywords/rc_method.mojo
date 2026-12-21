struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def m(self, a: Int, b: Int):
        print(self.n, a, b)


def main():
    var s = S(n=5)
    s.m(b=1, a=2)
    S.m(s, b=1, a=2)
    S.m(b=1, a=2, self=s)
