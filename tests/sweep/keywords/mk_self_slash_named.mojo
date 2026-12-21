struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def m(self, /, *, a: Int):
        print(self.n, a)


def main():
    var s = S(1)
    S.m(self=s, a=2)
