trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def g(x: K) -> Int:
    return 1


def main():
    var t0 = S(1)
    print(t0.f())
