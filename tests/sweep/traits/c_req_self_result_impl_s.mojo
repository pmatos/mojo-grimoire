trait K:
    def f(self, y: Int) -> Self:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self, y: Int) -> S:
        return S(y)


def main():
    var t0 = S(1)
    print(t0.n)
