trait K:
    def f(self, y: Int) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def h(self) -> Int:
        return q


def main():
    var t0 = S(1)
    print(t0.n)
