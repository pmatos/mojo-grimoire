struct S[n: Int, m: Int = 4]:
    def __init__(out self):
        pass

    def p(self):
        print(self.n, self.m)


def main():
    S[n=1]().p()
    S[m=1, n=2]().p()
    var s: S[m=3, n=2] = S[2, 3]()
    s.p()
