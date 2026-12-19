trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K, K):
    var n: Int

    def f(self) -> Int:
        return self.n


def main():
    print(S(3).f())
