trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n

    def h(self) -> Int:
        return 1


def g[T: K](x: T) -> Int:
    return x.h()


def main():
    print(g(S(2)))
