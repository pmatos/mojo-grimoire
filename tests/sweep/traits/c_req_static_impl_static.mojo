trait K:
    @staticmethod
    def f(y: Int) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    @staticmethod
    def f(y: Int) -> Int:
        return y


def main():
    var t0 = S(1)
    print(t0.n)
