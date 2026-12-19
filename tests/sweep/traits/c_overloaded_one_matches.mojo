trait K:
    def f(self, y: Int) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self, y: Bool) -> Int:
        return 0

    def f(self, y: Int) -> Int:
        return y + 1


def main():
    print(S(1).f(4), S(1).f(True))
