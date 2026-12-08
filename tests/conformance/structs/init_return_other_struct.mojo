struct T:
    var k: Int

    def __init__(out self, k: Int):
        self.k = k


struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n
        return T(1)


def main():
    var s = S(1)
    print(s.n)
