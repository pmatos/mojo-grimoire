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
    var t0 = S(1)
    var t1 = S(1)
    print(t0.f(4), t1.f(True))
