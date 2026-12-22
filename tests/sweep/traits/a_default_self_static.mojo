trait K:
    @staticmethod
    def st(d: Int) -> Int:
        ...

    def f(self) -> Int:
        return Self.st(3)


@fieldwise_init
struct S(K):
    var n: Int

    @staticmethod
    def st(d: Int) -> Int:
        return d + 1


def main():
    var s = S(4)
    print(s.f())
