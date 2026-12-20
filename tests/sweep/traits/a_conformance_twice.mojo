trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K, K):
    var n: Int

    def f(self) -> Int:
        return self.n


def main():
    var t0 = S(3)
    print(t0.f())
