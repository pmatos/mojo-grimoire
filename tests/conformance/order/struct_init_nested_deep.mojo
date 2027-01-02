struct S(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, other: S):
        self.n = other.n


def main():
    var z = S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    print(z.n)
