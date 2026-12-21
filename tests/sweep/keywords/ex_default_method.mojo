struct S:
    var n: Int

    def __init__(out self, n: Int = 3, *, k: Int = 4):
        self.n = n * k

    def m(self, a: Int = 1, b: Int = 2):
        print(self.n, a, b)


def main():
    S().m(b=5)
    S(k=2).m()
    S(2, k=2).m(7)
